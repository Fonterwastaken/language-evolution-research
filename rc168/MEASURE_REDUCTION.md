# RC168 — measure-theoretic bridge

Adds four candidate Lean declarations for countable nonnegative trace averaging (Tonelli), finite pushforward weights, normalization, and their composition. The prior analytical reduction is in RC159. The new lemmas assume measurability and almost-sure equality of the per-seed total with its representative. They do not yet derive those hypotheses for arbitrary stochastic histories or identify every physical cost with the nonnegative trace contributions. The module is not certified until the actual compiler and axiom audit report success.

The fixed RC161 checkpoint remains unchanged: 397 main declarations plus 8 RC101 declarations, all six workflows passed. Extension count is tracked separately.
