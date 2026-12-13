# 周期指数交替链的最优统一刚性常数

对周期指数交替链，求出能量余量控制相邻间距因子变差的最佳统一常数。仓库包含数学证明、Lean 4 下界验证和 Python 精确有理数检验。

## 定理

固定 $0<\rho<1$。给定长度 $N\ge 2$ 的环和参数 $0\le q_i\le\rho$，下标按模 $N$ 计算。令

$$
t_i=\frac{1-q_i}{1+q_i},\qquad p_i+q_i p_{i+1}=1-q_i .
$$

第二式唯一确定周期解 $p$。记 $D=\sum_i(t_i-p_i)$ 为能量余量，$V=\sum_i(q_{i+1}-q_i)^2$ 为相邻参数的平方变差，则

$$
D\ \ge\ \frac{1-\rho}{(1+\rho)^5}\,V .
$$

这个系数对所有周期统一最优。即使只在偶数周期、$V>0$ 的构型上取 $D/V$ 的下确界，也得到同一系数。这里允许周期长度和平均间距变化。在指数相互作用的粒子模型中，$q_i=e^{-\kappa d_i}$，其中 $d_i$ 是第 $i$ 个间距。

## 证明与先行工作

下界证明先用相邻两条递推式将 $q_{i+1}-q_i$ 写成相邻两个 $p$ 差分的线性组合，再代入已知的能量恒等式。最优性证明从三角形轮廓构造一族可行的长偶周期链，沿着这族链，$D/V$ 收敛到上述系数。[完整推导与显式构造](研究笔记.md)

一般偶周期的能量恒等式和四点链的定量估计均有先行工作。本笔记给出跨周期的最佳系数及其逼近构造，文末列出了查新范围。[已有能量恒等式](https://github.com/xiujiang4/alternating-particle-chains/blob/d0319eb961ece2e24d1e8c5001ca77153a8bf2c1/notes/chain-stability.md#L25-L33) · [已有四点估计](https://github.com/wjmdd/codex-research-pipeline/blob/09bbd55e070eb4884472e7000e20154825769c6f/alternating_chain_quantitative_rigidity.lean)

## 复现

在仓库根目录运行以下命令。Lean 使用仓库固定的 4.28.0 工具链，Python 3 脚本只依赖标准库。

~~~sh
lake env lean Rigidity.lean
python3 check.py
~~~

第一条命令核验任意有限周期的统一下界，并打印三个定理的公理依赖。主定理为 `CyclicRigidity.cyclicBound`。最优常数的逼近构造和极限步骤见书面证明。[Lean 源码](Rigidity.lean) · [编译记录与源码 SHA-256](lean-verification.json)

第二条命令精确检查 5,456 个网格构型、200 个固定种子的有理构型，以及四个逼近最佳常数的例子。当 $\rho=3/4$、$N=512$ 时，程序输出的 $D/(C_*V)$ 为 $1.00825684$。[检验脚本](check.py)
