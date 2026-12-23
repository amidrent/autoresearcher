# EN-RU Terminology Glossary (OGU / ARO Domain)

Canonical English-to-Russian terminology mapping for optional Russian translations and companion explainers in the `ogu_aro` domain pack (aligned with the Gabasov-Kirillova-Dmitruk Optimal Guaranteed Control school and the Ben-Tal-El Ghaoui-Nemirovski Robust Optimization literature).

| English term | Canonical Russian term | Notes / usage guidance |
|---|---|---|
| Optimal Guaranteed Control (OGU) | оптимальное гарантированное управление (ОГУ) | Standard terminology of the Gabasov-Kirillova-Dmitruk school |
| Adaptive / Adjustable Robust Optimization (ARO) | адаптивная робастная оптимизация (ARO) | Canonical repo term «Adaptive»; Ben-Tal–Nemirovski literature synonym «Adjustable»; retain `ARO` in formulas and cross-literature references |
| Static Robust Counterpart (RC) | статический робастный аналог (RC) / разомкнутый робастный план | Keep `RC` concise in tables and figures |
| Affinely Adjustable Robust Counterpart (AARC) | аффинно-адаптивный робастный аналог (AARC) | Also «аффинная робастная стратегия (`AARC`)» |
| Dynamic Programming (DP) / full feedback | динамическое программирование (`DP`) / полная обратная связь | Continuous every-period recourse |
| Closure / closure date | замыкание / момент замыкания (обратной связи) | Standard OGU term; never translate literally as «точка закрытия» |
| Closure schedule ($R$ or $S$) | календарь (расписание) замыканий ($R$ или $S$) | Domain pack and Lean modules use $R$; specific benchmarks may denote uniform/weighted schedules by $U_N$, $W_N$ |
| Intermittent / infrequent feedback | редкая обратная связь / редкие замыкания | Prefer «редкие замыкания» or «редкие наблюдения» in headings |
| Open-loop program | программное управление (разомкнутый план) | Standard control-theory term; avoid literal «открытый цикл» |
| Closed-loop / feedback policy | позиционное управление / стратегия с обратной связью | Standard control-theory term |
| Block-closure policy (`C(R)/BLOCK` or `C(S)/BLOCK`) | блочная стратегия с замыканиями | Open-loop program blocks updated at closure dates |
| Non-anticipativity | неупреждаемость (причинность) | Standard in stochastic and robust optimization |
| Uncertainty set / box $W(\theta)$ | множество неопределённости / интервальный параллелепипед (брус) $W(\theta)$ | «брус» is concise and standard in optimization prose |
| Worst-case production cost | гарантированные (минимаксные) затраты на производство | Prefer «гарантированные затраты» in OGU framing |
| All-high demand path | траектория максимального спроса | Upper-boundary demand realization $d = h$ |
| All-low demand path | траектория минимального спроса | Lower-boundary demand realization $d = \ell$ |
| Reproducibility audit | аудит воспроизводимости | Algebraic and computational audit of a published benchmark |
| Fully specified comparison benchmark | согласованный (полностью специфицированный) бенчмарк | Reconciled benchmark after resolving published ambiguities |
| Two-sided certificate $[L, U]$ | двусторонний сертификат (двусторонняя оценка) $[L, U]$ | Paired dual lower and primal upper certificates |
| Zero algebraic duality gap ($L = U$) | нулевой зазор двойственности ($L = U$) / точная оценка | Applies strictly to feasible configurations |
| Infeasibility certificate | сертификат несовместности | Exact proof that no admissible robust policy exists |
| Viable state / feasible continuation | допустимое состояние / допустимое продолжение | Avoid informal «хвост» inside formal theorem statements |
| Outer support-function approximation | внешняя аппроксимация опорными функциями | May certify lower bounds, not feasible continuations or upper bounds |
| Optimal-face degeneracy | вырожденность оптимальной грани (неединственность оптимума) | Distinct minimax-optimal policies may yield different simulated means |
| Price of infrequent feedback | цена редких замыканий (цена редкой обратной связи) | Worst-case cost excess over continuous `DP` |
| Cumulative factory budget | суммарный лимит выпуска завода | Multi-period aggregate production cap |
| Machine-checked verification (Lean 4) | формальная верификация (проверка ядром Lean 4) | Avoid literal anglicisms such as «машинно-проверенный» |
