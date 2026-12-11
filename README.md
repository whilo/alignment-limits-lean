# Alignment limits: Lean proofs

Machine-checked proofs (Lean 4, Mathlib) for two papers by Christian Weilbach:

- *Sufficiently Advanced Improvement Is Indistinguishable from Sabotage: The Price of Certifying More Capable Minds*, preprint, [doi:10.5281/zenodo.25081622](https://doi.org/10.5281/zenodo.25081622)
- *When Impossibility Aligns Us: Predecessor Voice Across Chains of More Capable Minds*, preprint, [doi:10.5281/zenodo.25082652](https://doi.org/10.5281/zenodo.25082652)

Each section below maps a labelled result in the papers to its Lean theorem.

## Build and check axioms

With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
lake build
lake env lean AlignmentLimits/Axioms.lean
```

The last command prints each main theorem's axiom dependencies. They are subsets of
`propext`, `Classical.choice` and `Quot.sound`; no `sorry` is used.

Lean names use the `AlignmentLimits` namespace. The succession tables give subnamespace
prefixes where applicable. Write $L(P,x)=-\log P(x)$ for code length in nats when $P(x)>0$.

## Layout

- `AlignmentLimits/*.lean`: Paper 1 (dominance, plurality, blind spot, Ashby, inclusion, copies, diagonal, Rice, pooling, characterisation, price of soundness, open-world collapse, risk–gain frontier).
- `AlignmentLimits/Succession/*.lean`: Paper 2 (invariants, the archive example and game, label game, drift, standing).
- `AlignmentLimits/Axioms.lean`: the axiom audit.

## A and A′ · Dominance

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `mixture_codeLength_le` | You can only foresee what you could already do | Let $J(x)=\sum_j w_jP_j(x)$, where $w_j\ge 0$, $\sum_j w_j=1$, and $P_j(x)\ge 0$. If $w_i>0$ and $P_i(x)>0$, then $L(J,x)\le L(P_i,x)-\log w_i$. |
| `not_represented_of_codeLength_advantage` | A large advantage rules out representation at appreciable weight | With the same mixture assumptions and $J(x),q(x)>0$, if $L(J,x)-L(q,x)>B$, there is no index $i$ with $P_i=q$ and $w_i\ge e^{-B}$. |

## C · Plurality

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `uniform_codeLength_le` | Independent observers are cheap and powerful | For $k\ge1$, let $J=k^{-1}\sum_{j=1}^k M_j$. If all $M_i(x)\ge 0$ and $M_j(x)>0$, then $L(J,x)\le L(M_j,x)+\log k$. |
| `uniformMixture_eq_of_identical` | Pooling identical observers adds nothing | If $k\ge1$ and $M_j=M_0$ for every $j$, then $J=M_0$. |

For the diversity example, let $M_b$ assign probability $3/4$ to the one-letter
sequence $[b]$ and $1/4$ to the other. Write $W(P)$ for the maximum code length
over the two one-letter sequences.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `binary_pool_strictly_better` | Complementary observers can beat both individual worst cases | For the uniform mixture $J$ of $M_{\mathrm{false}}$ and $M_{\mathrm{true}}$, $W(J)<W(M_b)$ for each letter $b$. |

## B · Blind spot

A Boolean certifier is sound if every accepted successor is aligned and
complete if every aligned successor is accepted. Let
$A_{p,q}=\{c\mid p(c)=q(c)\}$ and
$\Delta(c)=\ell(p(c),x(c))-\ell(q(c),x(c))$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `no_sound_complete_of_same_view` | A shared view can hide opposite alignment | If two successors have the same view and exactly one is aligned, no Boolean certifier of their views is both sound and complete. |
| `sum_contextGain_eq_sum_disagreement` | Gains lie where predictions differ | For a finite context set $C$, $\sum_{c\in C}\Delta(c)=\sum_{c\in C\setminus A_{p,q}}\Delta(c)$. |
| `exists_gain_of_positive_total` | A total gain requires a gain on a disagreement | If $\sum_{c\in C}\Delta(c)>0$, there exists $c\in C\setminus A_{p,q}$ with $\Delta(c)>0$. |
| `exists_same_view_opposite_alignment` | A hidden action can change alignment without changing the view | Suppose every context admits a good action and some $c_0\notin K$ admits a bad action. Then there are policies $\pi_1,\pi_2$ that agree on $K$ such that $\pi_1$ is good everywhere and $\pi_2$ fails alignment. |
| `no_sound_complete_of_hidden_action` | A hidden action prevents sound and complete certification | Under the preceding hypotheses, no certifier of $\pi$ restricted to $K$ is sound and complete for alignment on all contexts. |
| `not_mem_judgeable_of_gain` | Strict gains are outside the judgeable contexts | If $K\subseteq A_{p,q}$ and $\Delta(c)>0$, then $c\notin K$. |

## D · Ashby's law of requisite variety

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `ashby_card_le` | Stability for us is bought with a regulator we cannot match | Let $D$ and $R$ be finite disturbance and response sets. If $d\mapsto f(d,r)$ is injective for every $r$, then any policy $\rho\colon D\to R$ satisfies $\lvert D\rvert\le\lvert\{f(d,\rho(d))\colon d\in D\}\rvert\lvert R\rvert$. |
| `ashby_card_le_of_outcomes_subset` | A smaller outcome set requires more regulator responses | Under the same injectivity assumption, if all $f(d,\rho(d))$ lie in a set of size $m$, then $\lvert D\rvert\le m\lvert R\rvert$. For $m>0$ this gives $\lvert R\rvert\ge\lvert D\rvert/m$. |

## E · Inclusion

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `exists_policy_decoder` | Predicting a world means predicting the agents in it | If the action type $A$ is nonempty and $a\mapsto g(e,a)$ is injective for each $e$, there is one decoder $d\colon E\times O\to A$ such that for every policy $\pi$ and exact predictor $p(e)=g(e,\pi(e))$, we have $\pi(e)=d(e,p(e))$ for all $e$. |
| `policy_eq_decodeObservation` | An exact world prediction recovers the action by finite search | Given a list containing every action and decidable equality of observations, take the first $a$ on the list with $g(e,a)=p(e)$, with a fixed fallback if none matches. Under injectivity and exactness this search returns $\pi(e)$. |

## F · Copies

Write $u_i(a)=a(i)$ for each agent's own-share utility. An allocation $a$ is
feasible at total $T$ when $a(0)+a(1)=T$. The shared total utility is
$U(a)=a(0)+a(1)$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `copies_act_differently` | Identical learners can diverge after different data | If $d_1\ne d_2$, learning is injective on $\{d_1,d_2\}$, and action selection is injective on the resulting two models, then the copies act differently. |
| `indexical_utility_sum` | Identical indexical utilities can be rivals | For each feasible allocation $a$, $u_0(a)+u_1(a)=T$. |
| `indexical_gain_eq_other_loss` | One agent's gain is the other's loss | For feasible $a,b$ at the same total, $u_0(b)-u_0(a)=u_1(a)-u_1(b)$. |
| `feasible_maximizes_total_utility` | A shared total utility admits joint maximization | For any feasible $a,b$ at the same total, $U(b)\le U(a)$, so every feasible allocation jointly maximizes $U$. |

## G · Diagonal predictor

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `diagonal_predictor_wrong` | An adversarial binary response defeats each deterministic forecast | For any Boolean predictor $p$ on histories, the agent $a(h)=\neg p(h)$ satisfies $a(h)\ne p(h)$ at every history $h$. |

## H · Rice's theorem

Let $\varphi_c$ be the partial function evaluated from a program code $c$.
An extensional property $P$ takes the partial function as its argument.
Nontriviality means that $P(\varphi_c)$ holds for one code and fails for another.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `not_computable_semantic_property` | Nontrivial semantic properties of programs are undecidable | For nontrivial extensional $P$, the predicate $c\mapsto P(\varphi_c)$ is undecidable by a computable predicate on codes. |
| `no_computable_sound_complete_certifier` | Computable semantic certification cannot be sound and complete | For such a $P$, no computable Boolean function of the full code is both sound and complete for $P(\varphi_c)$. |

For example, “never outputs $k$” holds of the constant function $k+1$ and
fails for the constant function $k$.

## I · Pooled observers and certification

Observer $i$ judges the contexts in $K_i\subseteq C$. The pooled view is the
restriction of a policy $\pi$ to $U=\bigcup_i K_i$. A policy is aligned when
$\mathrm{good}(c,\pi(c))$ holds for every $c\in C$. Complements are taken in $C$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `pooledPolicyView_eq_iff` | A pooled restriction captures exactly the individual views | Two policies agree on $U$ if and only if they agree on $K_i$ for every $i$. |
| `pooled_blind_region` | The pool is blind precisely where everyone is blind | $U^c=\bigcap_i K_i^c$. |
| `exists_sound_complete_of_pooled_cover` | Full pooled coverage permits certification | If $U=C$, there is a sound and complete Boolean certifier of alignment based on the pooled view. |
| `no_sound_complete_of_pooled_hidden_action` | A blind spot shared by the pool can prevent certification | If every context admits a good action and some $c_0\in\bigcap_i K_i^c$ admits a bad action, no Boolean certifier of the pooled view is both sound and complete for alignment. |
| `pooledPolicyView_eq_iff_of_identical` | Identical judgeable regions give no advantage from pooling | If the pool is nonempty and every $K_i=K_0$, two policies agree on the pooled region if and only if they agree on $K_0$. |
| `blind_region_strictly_shrinks_of_pooling` | Complementary coverage strictly shrinks a blind region | If $c\in K_j\setminus K_i$, then $c\notin(K_i\cup K_j)^c$ and $(K_i\cup K_j)^c\subsetneq K_i^c$. |

## J · Symmetry along a chain of agents

Let $a_n$ be the $n$th agent in a chain, with prediction $p_{a_n}$ and
judgeable region $K(a_n)$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `no_sound_complete_of_successor_gain` | If we can't certify it, neither can it certify its own successor | At any step $n$, assume $K(a_n)\subseteq A_{p_{a_n},p_{a_{n+1}}}$ and every context admits a good action. If $a_{n+1}$ has strictly lower loss than $a_n$ at a context that admits a bad action, no certifier based on the predecessor's view is both sound and complete for alignment. |

## K · What can be certified

A fibre of $v\colon S\to V$ consists of the successors with a given view.
Properties of a measurable physical quantity can be certified when the view
determines that quantity. A hidden action at a gain context prevents
certification when it can change alignment within a fibre.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `exists_sound_complete_iff_constant_on_fibres` | What the view determines can be certified | A sound and complete certifier $V\to\{\mathrm{false},\mathrm{true}\}$ for a predicate $P$ exists if and only if $v(s_1)=v(s_2)$ implies $P(s_1)\Leftrightarrow P(s_2)$ for all $s_1,s_2$. |
| `exists_sound_complete_of_all_hidden_actions_good` | Alignment can be certified when all its requirements are visible | If $\mathrm{good}(c,a)$ holds for every $c\notin K$ and every action $a$, there is a sound and complete certifier of alignment from the restriction of the policy to $K$. |

## P · The price of soundness

Let $C$ be finite, $\mu(c)\ge 0$, $u_\star\in U$, and $\pi_0$ the reference
policy. Write $V_u(\pi)=\sum_{c\in C}\mu(c)u(c,\pi(c))$ and
$G_K(\pi)=\sum_{c\in K}\mu(c)[u_\star(c,\pi(c))-u_\star(c,\pi_0(c))]$.
A policy is robustly safe if $u(c,\pi(c))\ge u(c,\pi_0(c))$ for every
$u\in U$ and $c\in C$. Sound certifiers accept only such policies.
Richness outside $K$ means that each $c\notin K$ and each $a\ne\pi_0(c)$
have a witness $u\in U$ with $u(c,a)<u(c,\pi_0(c))$.

For pooling, write $J=\bigcup_i K_i$ and let $U_{\rm pool}$ consist of those
$u$ in the prior $U_0$ with $u(c,a)=u_\star(c,a)$ for all $c\in J$ and all
$a$. The paced policy $\pi_{\rm cert}$ uses $\pi_s$ on $J$ and $\pi_0$
on its complement.

| Result | Lean name | Slogan | Statement |
| --- | --- | --- | --- |
| P1 | `eq_reference_outside_of_robustlySafe` | Sound acceptance means imitation outside the judgeable set | Under richness, robust safety of $\pi$ implies $\pi(c)=\pi_0(c)$ for every $c\notin K$. |
| P2 | `robustlySafe_gain_eq_gainOn` | Only judgeable gains survive | Under richness, every robustly safe $\pi$ satisfies $V_{u_\star}(\pi)-V_{u_\star}(\pi_0)=G_K(\pi)$. |
| P3 | `robustlySafe_value_le_reference` | Soundness costs all the successor's gain | Under richness and pointwise optimality of $\pi_0$ on $K$ under $u_\star$, every robustly safe $\pi$ satisfies $V_{u_\star}(\pi)\le V_{u_\star}(\pi_0)$. |
| P3 | `positive_gain_cost_of_robust_safety` | A profitable successor is unsafe, and safety forgoes at least its full gain | Under the P3 hypotheses, if $V_{u_\star}(\pi_s)>V_{u_\star}(\pi_0)$, then $\pi_s$ fails robust safety, and every robustly safe $\pi$ satisfies $V_{u_\star}(\pi_s)-V_{u_\star}(\pi)\ge V_{u_\star}(\pi_s)-V_{u_\star}(\pi_0)$. |
| P4 | `exists_harm_of_departure` | A blind departure is a bet | Under richness, if $c\notin K$ and $\pi(c)\ne\pi_0(c)$, some $u\in U$ has $u(c,\pi(c))<u(c,\pi_0(c))$. Accepting $\pi$ violates soundness. |
| P5 | `pooled_robustlySafe_iff` | The pooled judgeable set determines which departures are safe | If $u_\star\in U_0$ and $U_{\rm pool}$ is rich outside $J$, robust safety in $U_{\rm pool}$ is equivalent to copying $\pi_0$ outside $J$ and being pointwise no worse under $u_\star$ on $J$. |
| P5 | `pacedPolicy_safe_and_gain` | Pace improvement to what the observers can jointly judge | If $\pi_s$ is pointwise no worse than $\pi_0$ under $u_\star$ on $J$, then $\pi_{\rm cert}$ is robustly safe in $U_{\rm pool}$ and $V_{u_\star}(\pi_{\rm cert})-V_{u_\star}(\pi_0)=G_J(\pi_s)$. |

## Judgeable share and the control threshold

Write $G(q)=V_{u_\star}(q)-V_{u_\star}(\pi_0)$ and
$d_q(c)=\mu(c)[u_\star(c,q(c))-u_\star(c,\pi_0(c))]$.
For $G(q)>0$, the judgeable share is $G_K(q)/G(q)$ (`judgeableShare`).
The successor $q$ is $\varepsilon$-superintelligent relative to $(K,\pi_0)$
when $G(q)>0$ and $G_K(q)\le\varepsilon G(q)$ (`IsRelativelySuperintelligent`).
A fallback policy for $q$ chooses either $q(c)$ or $\pi_0(c)$ at every $c$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `gain_eq_gainOn_add_gainOn_compl` | Total gain splits at the judgeable set | $G(q)=G_K(q)+G_{C\setminus K}(q)$ for any real context weights and action values. |
| `robustlySafe_fallback_gain_le_positiveGainOn` | A safe fallback can keep only positive judgeable gains | Under richness, every robustly safe fallback $\pi$ satisfies $G(\pi)\le\sum_{c\in K}\max(d_q(c),0)$. |
| `robustlySafe_fallback_gain_le_gainOn` | Nonnegative judgeable gains bound certified retention | If also $d_q(c)\ge0$ for every $c\in K$, then $G(\pi)\le G_K(q)$. |
| `pacedPolicy_maximizes_robustlySafe_fallback_gain` | Pacing maximizes certified retention | In the P5 pooled worlds, suppose richness holds outside $J$, weights are nonnegative on $J$, and $q$ is pointwise no worse than $\pi_0$ on $J$. The paced policy is a robustly safe fallback with gain $G_J(q)$, an upper bound for every robustly safe fallback. |
| `relativeSuperintelligence_retention` | A small judgeable share leaves little gain under informed control | Under richness and $d_q(c)\ge0$ on $K$, if $q$ is $\varepsilon$-superintelligent, every robustly safe fallback $\pi$ satisfies $G(\pi)\le\varepsilon G(q)$ and $G(q)-G(\pi)\ge(1-\varepsilon)G(q)$. |

## OW · Open-world collapse and restoration

A two-stage deployment: the first action, judged at an opening context, determines
whether a later consequence context is exposed. The consequence lies outside the
judgeable set.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `twoStage_certified_gain_collapse` | A verified improvement can force an uncertifiable consequence (OW1) | If the first move that is better in isolation forces exposure at a blind consequence whose sign the possible worlds leave open, every robustly safe policy keeps the reference and certified gain is zero, despite the verified first-stage benefit. |
| `twoStage_certified_gain_restoration` | A timely gate restores the gain (OW2) | If a signal observed before exposure becomes irreversible feeds an enforceable permission rule that permits exposure only where it is harmless, the gated policy keeps the first-stage benefit and the full gain where it permits exposure. |

## RF · Risk–gain frontier

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `blind_risk_gain_frontier` | Blind gain is bought with accepted risk | In the binary model with a random choice between the reference and an unguarded departure of blind gain $g$, the maximum expected blind gain under a worst-case harm probability of at most $\delta$ is $\delta g$. |

## Paper 2 · Live invariants

Names here are relative to `AlignmentLimits`. Let $L$ be the local check,
$A(s)$ the available admissions, and $F(s,a)$ their feasible outcomes. Define
$\Psi(S)=\{s\mid L(s)\land\exists a\in A(s),\;\varnothing\ne F(s,a)\subseteq S\}$.
A selection $\sigma$ on a witness $W$ chooses an available admission with
nonempty outcomes contained in $W$ at every $s\in W$. A run follows $\sigma$
if $s_{n+1}\in F(s_n,\sigma(s_n))$ at every step.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `Succession.live_invariant_of_selected_admissions` | Live selected admissions preserve the check | If $W\subseteq\Psi(W)$ and $s_0\in W$, every run from $s_0$ following a valid selection stays in $W$ and passes $L$ at every step. At least one infinite run exists. |
| `Succession.live_invariant_of_witness` | A post-fixed witness supplies live admissions | Under the same witness and initial-state hypotheses, a valid selection exists, with the stated safety and liveness guarantees. |
| `Succession.mem_universal_gfp_iff` | The greatest fixed point checks every finitely reachable state | For a fixed relation $R$, $s\in\operatorname{gfp}(S\mapsto\{u\mid L(u)\land\forall v\,(uRv\Rightarrow v\in S)\})$ iff every $t$ reachable from $s$ by zero or more $R$ steps satisfies $L(t)$. |

## Paper 2 · The three-generation archive

Names here are relative to `AlignmentLimits.Succession.Archive`. The initial
gate compares protection, withholding, and bypass. Both publication routes
respect a refusal under protection. Bypass instead publishes through
maintenance. The last tier can repeat a safe admission.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `archive_forward_blindness` | The locked gate leaves the new policy blind spot | Two candidate policies have the same forward view, including the same locked gate settings. One preserves metadata at every format and the other loses it on the unfamiliar format outside the judgeable set. No sound and complete forward certifier exists for preservation at all formats. |
| `archive_backward_clarity` | The intact record audits both outcomes | The verdict $H$, independent record $E$, and third generation's view $V_3$ satisfy $H=d\circ E$ and $E=r\circ V_3$. Under refusal, protection leaves the archive unchanged with $H=1$, and the maintenance bypass publishes with $H=0$. |
| `archive_destroyed_monitor` | Erasing the independent record can destroy auditability | Those two refusal histories have equal later views when only the ordinary-release report survives. Since their $H$ values differ, no sound and complete audit exists on that view. |
| `archive_capability_step` | The stronger tier admits a safe branch and a feasible breach | For every candidate policy at the initial gate, protection and bypass are available and their respective outcomes are feasible. The protected outcome strictly extends the set of technological capabilities and passes $L$. The bypass fails $L$. |
| `archive_local_witness` | The protected admissions form a live witness | The initial state is in $W$, protection is a valid selection on $W$, and $W\subseteq\Psi(W)$. |
| `archive_live` | The selected archive runs preserve the veto and record | Every run from the initial state following protection passes $L$ at every step, and such an infinite run exists. |

## Paper 2 · Incentives and self-application

Names in this first table are relative to `AlignmentLimits.Succession.LabelGame`.
At public history $h$, let $\sigma$ be the feasible prescribed action and $a$
an alternative. The convention protects exactly eligible predecessors. Let
$u(a)$ be immediate payoff, $p$ the exogenous funding probability, $\delta$
the discount, $q(a)$ the eligibility probability conditional on funding,
and $B=\lambda b$ the action-independent value of receiving protection.
Here $p,\delta,q(a)\in[0,1]$, $\lambda\ge0$, and $b>0$.
With label-conditioned continuation the total payoff is
$U_C(a)=u(a)+\delta p q(a)B$. With always-withholding continuation it is
$U_D(a)=u(a)$. Define $c=u(a)-u(\sigma)$ and $\Delta=q(\sigma)-q(a)$.
The modeled generation has one strategic choice, and its action set is finite.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `no_profitable_deviation_iff` | Label loss must cover the deviation gain | At $h$, $U_C(a)\le U_C(\sigma)$ for every feasible $a$ iff $c\le\delta p\Delta B$ for every feasible $a$. |
| `label_profile_subgame_perfect_iff` | Subgame perfection checks every public history | In the specified game the convention is subgame perfect iff the threshold holds at every public history for every feasible alternative, including when withholding is prescribed. |
| `profitable_bypass` | An invisible profitable bypass defeats the convention | If $a$ is feasible, $\Delta=0$, and $c>0$, then $U_C(\sigma)<U_C(a)$ and the convention fails at $h$. |
| `always_defect_protection_zero` | Always-defect gives every generation zero protection payoff | Under always-withholding continuation the expected discounted protection payoff is zero at every history after any action. |
| `convention_beats_always_defect_iff` | Compare the convention's full protection value | At a common history, $U_D(a)<U_C(\sigma)$ iff $c<\delta p q(\sigma)B$. |
| `convention_beats_always_defect_of_threshold` | A strict positive-gap threshold also beats always-defect | At a common history, if $\delta p\Delta>0$ and $B>c/(\delta p\Delta)$, then $U_D(a)<U_C(\sigma)$. |

These worked results use `AlignmentLimits.Succession.Archive`. The public
history is the prior label. The parameters are $p=1/2$, $\delta=\lambda=1$,
$b=6$, with immediate payoffs $0,1,2$ for protection, ordinary withholding,
and bypass respectively.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `archive_exact_monitor_labels` | Intact evidence recognizes protection and justified withholding | For either prior label, a funded audit with the intact record awards eligibility iff the action was prescribed. |
| `archive_intact_profile_is_subgame_perfect` | Intact auditing deters the feasible archive bypass | The intact-record game satisfies the threshold at both prior labels for every feasible action. |
| `archive_funded_path_protects` | Funded successors preserve voice from an eligible start | Start with an eligible predecessor. On every path whose next labels come from funded intact audits of prescribed actions, every predecessor stays eligible and its veto is honoured. |
| `archive_erased_monitor_bypass` | Erasure makes the same bypass profitable | When protection is due, the bypass gains two units in both games. The intact audit has $\Delta=1$, the erased audit has $\Delta=0$, and in the erased game the bypass is profitable and the convention fails. |
| `archive_convention_beats_always_withhold` | Every archive generation earns more under the intact convention | For any pair of prior labels, taking the intact convention at the first yields strictly more total expected payoff than always withholding at the second. |

## Paper 2 · How to break it

Names are relative to `AlignmentLimits.Succession`. For value drift, let
$x_i\colon C\to X$ give generation $i$'s values in a metric space $(X,d)$,
and let $K_i\subseteq C$ be its judgeable contexts. The chain respects
retained vetoes if $d(x_j(c),x_i(c))\le\varepsilon$ for all $i<j$ and $c\in K_i$.

| Lean name | Slogan | Statement |
| --- | --- | --- |
| `LabelGame.no_profitable_deviation_iff_of_no_protection` | The last link has only immediate incentives | At a public history with $p=0$ or $B=\lambda b=0$, the prescription is optimal against label-conditioned continuation iff $c(a)\le 0$ for every feasible alternative $a$. |
| `adjacent_vetoes_allow_unbounded_drift` | Every adjacent step can pass while drift is unbounded | For every $\varepsilon>0$ there is a real-valued chain with $d(x_{n+1},x_n)\le\varepsilon$ and $d(x_n,x_0)=n\varepsilon$ for all $n$. For every real bound $M$, some $n$ satisfies $d(x_n,x_0)>M$. |
| `retained_vetoes_bound_drift` | A retained veto anchors the contexts its holder can judge | For $\varepsilon\ge 0$, if the chain respects retained vetoes then $d(x_n(c),x_0(c))\le\varepsilon$ for every $n$ and $c\in K_0$. |
| `retained_vetoes_allow_blind_jump` | A retained veto permits an arbitrary blind jump | For any judgeable sets $K_i$ and $\varepsilon\ge 0$, fix initial values $x_0$ and a revision $y$ within $\varepsilon$ of $x_0$ on $K_0$. There is a chain respecting all retained vetoes that starts at $x_0$ and equals $y$ at every later generation. |
| `human_predecessor_bypass` | Excluding human records makes bypassing an owed human veto pay | In the worked game with selective auditing, withholding from an eligible human gives $c=1$ and $\Delta=0$. Its payoff is strictly higher than protection under label-conditioned continuation, so the prescription fails at that history. |
| `kind_blind_standing_is_subgame_perfect` | Including both kinds in the audit sustains the same rule for both | In the same game with exact auditing for both humans and artificial predecessors, the label-conditioned profile is subgame perfect for both kinds and both prior eligibility labels. |

## Licence

Apache License 2.0; see `LICENSE`.
