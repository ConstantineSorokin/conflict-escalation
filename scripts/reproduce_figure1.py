#!/usr/bin/env python3
"""Reproduce the garbling-path figures and numerical benchmarks of the paper.

The paper (main.tex, version 2-9) shows the probability of peace along the path
in Figure 1 (Section 3.2), with party 1's information improving from left to
right; the online appendix (online.tex) shows the equilibrium rank matching in
Figure O1 and reports the benchmark values printed below in Online Appendix OF.
Appendix D of main.tex constructs the path and proves the analytical bound
q_1 > 0.94 used in Theorem 3(ii).  The combined two-panel figure of an earlier
version can still be produced with --save-figure.

Computes rank matching v_t(u), planned exposures b_{1,t}(u), and the equilibrium
probability of peace q_t = q[F_t, F_0] along the one-sided garbling family

    F_t(x) = (1 - t) * x + t * x^20 / (x^20 + (1 - x)^20),   x in [0, 1],  0 <= t <= 1,

where party 2's posterior value follows F_0(y) = y (Uniform[0, 1]).

Usage:
    python3 scripts/reproduce_figure1.py
    python3 scripts/reproduce_figure1.py --save-figure figures/onesided-garbling-path.png
    python3 scripts/reproduce_figure1.py --save-peace figures/onesided-peace-path.png \
        --save-matching figures/onesided-rank-matching.png
"""

from __future__ import annotations

import argparse
from pathlib import Path
import numpy as np
from scipy.integrate import cumulative_trapezoid
from scipy.optimize import brentq, minimize_scalar
from scipy.special import expit


def solve_garbling_point(t: float, z_max: float = 35.0, n_grid: int = 200001) -> dict[str, np.ndarray | float]:
    """Closed-form integration in party-1 log-odds z = log(x / (1 - x)) without root-finding."""
    zs = np.linspace(-z_max, z_max, n_grid)
    dz = zs[1] - zs[0]

    # x = expit(z), 1 - x = expit(-z), sig20 = x^20 / (x^20 + (1 - x)^20) = expit(20 z)
    log_x = -np.logaddexp(0.0, -zs)
    log_one_m_x = -np.logaddexp(0.0, zs)
    log_sig20 = -np.logaddexp(0.0, -20.0 * zs)
    log_one_m_sig20 = -np.logaddexp(0.0, 20.0 * zs)

    # Exact log u = log F_t(x) and log(1 - u) = log(1 - F_t(x)) via logaddexp:
    if t == 0.0:
        log_u = log_x
        log_one_m_u = log_one_m_x
        du_dz = np.exp(log_x + log_one_m_x)
    elif t == 1.0:
        log_u = log_sig20
        log_one_m_u = log_one_m_sig20
        du_dz = 20.0 * np.exp(log_sig20 + log_one_m_sig20)
    else:
        log_u = np.logaddexp(np.log(1.0 - t) + log_x, np.log(t) + log_sig20)
        log_one_m_u = np.logaddexp(np.log(1.0 - t) + log_one_m_x, np.log(t) + log_one_m_sig20)
        du_dz = (1.0 - t) * np.exp(log_x + log_one_m_x) + 20.0 * t * np.exp(log_sig20 + log_one_m_sig20)

    logit_u = log_u - log_one_m_u
    # Note du / (u * (1 - u)) = d(logit_u), and (1/u - 1/x) * u * d(logit_u) / (1)?:
    # In z-coordinates, (Q_t(u) - u) / (Q_t(u) * u * (1 - u)) du
    #   = (1/u - 1/x) * du / (1 - u) = (exp(-log_u) - exp(-log_x)) * exp(-log_one_m_u) * du_dz * dz
    #   = (1 - exp(log_u - log_x)) * du_dz / (u * (1 - u)) * dz.
    d_logit_u_dz = du_dz * np.exp(-log_u - log_one_m_u)
    integrand_tail = (1.0 - np.exp(log_u - log_x)) * d_logit_u_dz

    # Since F_t(1/2) = 1/2 (z = 0 <=> u = 1/2), kappa_t = int_{z >= 0} integrand_tail dz:
    kappa = float(np.trapezoid(integrand_tail[zs >= 0.0], dx=dz))
    tails = cumulative_trapezoid(integrand_tail[::-1], dx=dz, initial=0.0)[::-1]
    logit_v = logit_u + tails
    log_v = -np.logaddexp(0.0, -logit_v)
    log_one_m_v = -np.logaddexp(0.0, logit_v)

    # b_{1,t}(u(z)) = int_{-\infty}^z v(s) / (1 - u(s)) * du_ds ds
    b_integrand = np.exp(log_v - log_one_m_u) * du_dz
    bs = cumulative_trapezoid(b_integrand, dx=dz, initial=0.0)

    # 1 - q_t = int_0^1 (1 - v(u)) * v(u) * exp(-b_{1,t}(u)) du
    disaster_integrand = np.exp(log_one_m_v + log_v - bs) * du_dz
    disaster = float(np.trapezoid(disaster_integrand, dx=dz))
    return {
        "zs": zs,
        "logit_u": logit_u,
        "logit_v": logit_v,
        "bs": bs,
        "kappa": kappa,
        "q": 1.0 - disaster,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save-figure", type=Path, default=None,
                        help="Optional output PNG path for the combined two-panel figure.")
    parser.add_argument("--save-peace", type=Path, default=None,
                        help="Optional output PNG path for the peace panel (Figure 1 of main.tex).")
    parser.add_argument("--save-matching", type=Path, default=None,
                        help="Optional output PNG path for the rank-matching panel (Figure O1 of online.tex).")
    args = parser.parse_args()

    q0_exact = 4.0 * np.e - 10.0
    end1 = solve_garbling_point(1.0, z_max=35.0, n_grid=400001)
    logit_u1 = end1["logit_u"]
    logit_v1 = end1["logit_v"]
    bs1 = end1["bs"]
    assert isinstance(logit_u1, np.ndarray) and isinstance(logit_v1, np.ndarray) and isinstance(bs1, np.ndarray)

    lv_50 = float(np.interp(0.0, logit_u1, logit_v1))
    b_50 = float(np.interp(0.0, logit_u1, bs1))
    lv_99 = float(np.interp(np.log(99.0), logit_u1, logit_v1))
    b_99 = float(np.interp(np.log(99.0), logit_u1, bs1))

    min_res = minimize_scalar(
        lambda t: float(solve_garbling_point(float(t), z_max=35.0, n_grid=40001)["q"]),
        bounds=(0.15, 0.45),
        method="bounded",
        options={"xatol": 1e-6},
    )
    t_min = float(min_res.x)
    q_min = float(min_res.fun)
    t_recross = float(
        brentq(
            lambda t: float(solve_garbling_point(float(t), z_max=35.0, n_grid=40001)["q"]) - q0_exact,
            t_min,
            0.75,
            xtol=1e-6,
        )
    )

    print("=== Garbling-Path Benchmarks (Figure 1, Appendix D, Online Appendix OF) ===")
    print(f"Symmetric baseline (t = 0):   q_0 = 4e - 10 = {q0_exact:.12f}")
    print(f"Local minimum:                t_min = {t_min:.6f}, q(t_min) = {q_min:.12f}")
    print(f"Recrossing of q_0:            t_recross = {t_recross:.6f}")
    print(f"Garbled endpoint (t = 1):     kappa_20 = {end1['kappa']:.12f}")
    print(f"                              q_1      = {end1['q']:.15f}")
    print(f"                              v_1(0.50) = {expit(lv_50):.6e}, b_1(0.50) = {b_50:.6e}")
    print(f"                              v_1(0.99) = {expit(lv_99):.6e}, b_1(0.99) = {b_99:.6e}")

    if args.save_figure is not None:
        import matplotlib.pyplot as plt

        ts = np.concatenate([np.linspace(0.0, 0.95, 77), np.linspace(0.955, 1.0, 31)])
        qs = [float(solve_garbling_point(float(t), z_max=35.0, n_grid=60001)["q"]) for t in ts]
        sol_min = solve_garbling_point(t_min, z_max=35.0, n_grid=60001)
        u_plot = np.linspace(1e-4, 1.0 - 1e-4, 1000)
        y_plot = np.log(u_plot / (1.0 - u_plot))
        v_min_plot = expit(np.interp(y_plot, sol_min["logit_u"], sol_min["logit_v"]))
        v_1_plot = expit(np.interp(y_plot, logit_u1, logit_v1))

        fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4), dpi=220)
        ax1.plot([0, 1], [0, 1], "--", color="#555555", lw=2.0, label=r"$t = 0$")
        ax1.plot(u_plot, v_min_plot, color="#b84a39", lw=2.3, label=fr"$t \simeq {t_min:.3f}$")
        ax1.plot(np.append(u_plot, 1.0), np.append(v_1_plot, 1.0), color="#1f4e78", lw=2.3, label=r"$t = 1$")
        ax1.set_xlim(0, 1)
        ax1.set_ylim(0, 1)
        ax1.set_xlabel(r"Party 1 quantile $u$")
        ax1.set_ylabel(r"Matched party 2 quantile $v_t(u)$")
        ax1.set_title("Equilibrium type matching")
        ax1.grid(alpha=0.25)
        ax1.legend(frameon=False)

        ax2.axhline(q0_exact, ls="--", color="#777777", lw=1.3)
        ax2.plot(ts, qs, color="#1f4e78", lw=2.5)
        ax2.scatter([0.0, t_min, t_recross, 1.0], [q0_exact, q_min, q0_exact, float(end1["q"])],
                    color=["#555555", "#b84a39", "#777777", "#1f4e78"], zorder=5)
        ax2.set_xlim(0, 1)
        ax2.set_ylim(0.86, 1.005)
        ax2.set_xlabel(r"Garbling parameter $t$")
        ax2.set_ylabel(r"Probability of peace $q_t$")
        ax2.set_title("Local decline and global reversal")
        ax2.grid(alpha=0.25)
        fig.tight_layout()
        args.save_figure.parent.mkdir(parents=True, exist_ok=True)
        fig.savefig(args.save_figure)
        print(f"Saved figure to {args.save_figure}")

    if args.save_peace is not None or args.save_matching is not None:
        import matplotlib.pyplot as plt

        plt.rcParams.update({"font.size": 11})
        if args.save_peace is not None:
            ts = np.concatenate([np.linspace(0.0, 0.95, 96), np.linspace(0.9525, 1.0, 40)])
            qs = np.array([float(solve_garbling_point(float(t), z_max=35.0, n_grid=60001)["q"])
                           for t in ts])
            q1 = float(end1["q"])
            fig, ax = plt.subplots(figsize=(7.2, 4.0), dpi=220)
            ax.axhline(q0_exact, ls="--", color="#777777", lw=1.2)
            ax.plot(ts, qs, color="#1f4e78", lw=2.4)
            ax.scatter([1.0, t_min, t_recross, 0.0], [q1, q_min, q0_exact, q0_exact],
                       color=["#1f4e78", "#b84a39", "#777777", "#555555"], zorder=5, s=28)
            ax.set_xlim(1.0, 0.0)  # better information to the right
            ax.set_ylim(0.86, 1.005)
            ax.set_xlabel(r"Garbling parameter $t$ (party 1's information improves to the right)")
            ax.set_ylabel(r"Probability of peace $q_t$")
            ax.annotate(rf"$t=1$: $q_1\approx{q1:.6f}$", xy=(1.0, q1), xytext=(0.80, 0.985),
                        arrowprops=dict(arrowstyle="-", color="#444444", lw=0.9))
            ax.annotate(rf"local minimum, $t\approx{t_min:.3f}$", xy=(t_min, q_min), xytext=(0.45, 0.895),
                        arrowprops=dict(arrowstyle="-", color="#444444", lw=0.9))
            ax.annotate(rf"recrossing, $t\approx{t_recross:.3f}$", xy=(t_recross, q0_exact),
                        xytext=(0.80, 0.905),
                        arrowprops=dict(arrowstyle="-", color="#444444", lw=0.9))
            ax.annotate(rf"$t=0$ (full information): $q_0\approx{q0_exact:.3f}$", xy=(0.0, q0_exact),
                        xytext=(0.36, 0.925),
                        arrowprops=dict(arrowstyle="-", color="#444444", lw=0.9))
            ax.grid(alpha=0.25)
            for side in ("top", "right"):
                ax.spines[side].set_visible(False)
            fig.tight_layout()
            args.save_peace.parent.mkdir(parents=True, exist_ok=True)
            fig.savefig(args.save_peace)
            plt.close(fig)
            print(f"Saved peace panel to {args.save_peace}")

        if args.save_matching is not None:
            sol_min = solve_garbling_point(t_min, z_max=35.0, n_grid=60001)
            u_plot = np.linspace(1e-4, 1.0 - 1e-4, 1000)
            y_plot = np.log(u_plot / (1.0 - u_plot))
            v_min_plot = expit(np.interp(y_plot, sol_min["logit_u"], sol_min["logit_v"]))
            v_1_plot = expit(np.interp(y_plot, logit_u1, logit_v1))
            fig, ax = plt.subplots(figsize=(5.6, 4.4), dpi=220)
            ax.plot([0, 1], [0, 1], "--", color="#555555", lw=1.8, label=r"$t = 0$")
            ax.plot(u_plot, v_min_plot, color="#b84a39", lw=2.2, label=fr"$t \approx {t_min:.3f}$")
            # At t = 1 the matching hugs the axes, so draw it above them and label it.
            ax.plot(np.append(u_plot, 1.0), np.append(v_1_plot, 1.0), color="#1f4e78", lw=2.2,
                    label=r"$t = 1$", clip_on=False, zorder=6)
            v1_99 = float(expit(lv_99))
            exp10 = int(np.floor(np.log10(v1_99)))
            mant = np.ceil(v1_99 / 10.0**exp10 * 10.0) / 10.0  # round up, so the bound holds
            ax.annotate(rf"$t=1$: $v_1(u)\leq{mant:.1f}\times10^{{{exp10}}}$ for $u\leq0.99$",
                        xy=(0.55, 0.0), xytext=(0.33, 0.10),
                        arrowprops=dict(arrowstyle="-", color="#444444", lw=0.9))
            ax.set_xlim(0, 1)
            ax.set_ylim(0, 1)
            ax.set_xlabel(r"Party 1 rank $u$")
            ax.set_ylabel(r"Matched party 2 rank $v_t(u)$")
            ax.grid(alpha=0.25)
            ax.legend(frameon=False)
            for side in ("top", "right"):
                ax.spines[side].set_visible(False)
            fig.tight_layout()
            args.save_matching.parent.mkdir(parents=True, exist_ok=True)
            fig.savefig(args.save_matching)
            plt.close(fig)
            print(f"Saved rank-matching panel to {args.save_matching}")


if __name__ == "__main__":
    main()
