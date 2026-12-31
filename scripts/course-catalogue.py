#!/usr/bin/env python3
"""Writes both editions of the catalogue of optimization techniques from one table, so rows cannot drift apart.

Usage: python3 scripts/course-catalogue.py
Writes course/{en,zh}/lectures/a1-catalogue.tex. A technique Dali has (yes or partly) needs an entry in TAG,
the first version tag with it. The version in the introduction is read from lakefile.toml.
"""
import pathlib, collections, re
top = pathlib.Path(__file__).resolve().parent.parent
version = re.search(r'^version = "(\d+\.\d+)', (top / "lakefile.toml").read_text(), re.M).group(1)
Y, P, N, D = 'yes', 'part', 'no', 'dropped'
mark = {'en': {Y:'yes', P:'partly', N:'no', D:'tried, off'}, 'zh': {Y:'已实现', P:'部分', N:'未实现', D:'试过，未启用'}}
S = []
def sec(en, zh): S.append((en, zh, []))
def row(en, zh, ref, st, noteen='', notezh=''): S[-1][2].append((en, zh, ref, st, noteen, notezh))

sec('Preprocessing','预处理')
row('Lexical normalization and simplification','词法规范化与化简','horrocks-ch9,thp2007',P,'NNF; trivial parts and repeated axioms dropped; no canonical ordering','NNF；丢弃平凡部分与重复公理；无规范排序')
row('Lazy unfolding','惰性展开','baader1994',Y)
row('Concept absorption','概念吸收','horrocks-ch9,thp2007',Y,'checked moves','每步经检查')
row('Role (domain) absorption','角色（domain）吸收','thp2007',Y)
row('Range absorption','值域（range）吸收','thp2007',P,'as a domain item: a value restriction on nodes with such an edge','按 domain 项处理：有该边的节点上加值限制')
row('Nominal absorption','nominal 吸收','thp2007',Y)
row('Binary absorption','二元吸收','binabsorption',N)
row('Partial absorption','部分吸收','steigmiller-phd,konclude',N)
row('Definition recovery (two inclusions as one definition)','定义恢复','thp2007',Y)
row('Synonym replacement','同义词替换','thp2007',N)
row('Told cycle elimination','told 环消除','thp2007',N)
row('Redundant subsumption elimination','冗余包含消除','thp2007',N)
row('Structural transformation to DL-clauses','结构变换为 DL 子句','msh2009',N)
row('Elimination of transitivity and role chains','传递性与角色链的消除','msh2009',P,'chains add checked implied edges','角色链用检查过的蕴含边')

sec('Calculus and model size','演算与模型规模')
row('Ancestor equality and pairwise blocking','祖先相等阻塞与成对阻塞','msh2009',Y)
row('Anywhere blocking','anywhere blocking','msh2009',P,'only without inverses and chains','仅限无逆角色、无角色链')
row('Core blocking','core blocking','coreblocking',N)
row('Individual reuse','个体复用','steigmiller-phd',N)
row('Hypertableau (hyperresolution)','hypertableau（超归结）','msh2009',N)
row('Algebraic reasoning for number restrictions','数量限制的代数推理','faddoul2008alcq',N,'large values counted, not enumerated','大基数用计数证明处理部分情形')
row('Pool-based merging','基于 pool 的合并','konclude',N)
row('NN rule for nominals with inverses and counting','NN 规则','shoiq',Y)
row('Trace technique (depth first, discard finished subtrees)','trace 技术（深度优先，丢弃已完成子树）','horrocks-ch9',N)
row('Structural procedure for a tractable fragment as a fast path','可处理片段的结构化快速通道','horrocks-ch9',N)

sec('Search','搜索')
row('Semantic branching','语义分支','horrocks-phd,thp2007',D,'no new ontology finished','未多解出任何本体')
row('Boolean constraint propagation','布尔约束传播','horrocks-ch9,thp2007',P,'forced disjunctions first','优先处理只剩一边的析取')
row('Backjumping','回跳','horrocks-ch9,thp2007',Y,'rebuilt proof is checked','重建的证明经检查')
row('Disjunct ordering heuristics (frequency, size, depth)','析取项排序启发式','thp2007',P,'structural rules only','仅结构性规则')
row('Activity or learning based ordering','基于活跃度或学习的排序','thp2007',P,'recent conflicts first','近期冲突优先')
row('Conflict (no-good) learning','冲突学习','steigmiller-phd',Y,'each replayed before use','使用前回放验证')
row('Rule scheduling with a ToDo list','ToDo 表规则调度','thp2007',P,'fixed priority over scans with memory','固定优先级加扫描记忆')
row('Successor expansion ordered by dependency age','按依赖先后安排后继扩展','horrocks-ch9',N)
row('Dynamic backtracking','动态回溯','horrocks-ch9',N)

sec('Caching, saving and data structures','缓存、状态保存与数据结构')
row('Satisfiability status caching','可满足性状态缓存','horrocks-phd',P,'satisfiable names read from models','从模型读出可满足名')
row('Unsatisfiability caching with dependencies','带依赖的不可满足缓存','steigmiller-phd',P,'learned conflicts','由冲突学习承担')
row('Caching with inverse roles','逆角色下的缓存','steigmiller-phd',N)
row('Completion graph caching and reuse','completion graph 缓存与复用','konclude',P,'tests may start from the consistency graph (0.38)','测试可从一致性检查的图出发（0.38）')
row('Caching blocking labels across tests','跨测试缓存阻塞标记','msh2009',N)
row('Cheap state saving and restoring','低代价的状态保存与恢复','thp2007',Y,'persistent data structures','持久化数据结构')
row('Combined generating rules','生成规则合并应用','thp2007',N)
row('Cached pseudo-models inside tableau expansion','扩展过程中使用缓存的伪模型','horrocks-ch9',N)
row('Indexed rule triggers and axioms','规则触发与公理索引','horrocks-ch9',Y)

sec('Classification and realization','分类与实例化')
row('Enhanced traversal (top and bottom search)','增强遍历','baader1994',P,'ordering with inherited superclasses','顺序加父类继承')
row('Told subsumers','told subsumer','baader1994,thp2007',Y)
row('Classification in definition order','按定义顺序分类','horrocks-ch9,baader1994',P,'higher rows of the hierarchy first','层次中靠上的行优先')
row('No bottom search for primitive names in an unfoldable KB','可展开知识库中原子名不做自底向上搜索','horrocks-ch9',N)
row('Told disjoints','told disjoint','thp2007',N)
row('Pseudo-model merging','伪模型合并','horrocks-phd,thp2007',P,'overlay of two checked models','叠合两个已检查模型')
row('Model-based pruning, known and possible subsumers','模型剪枝与已知/可能父类','glimm2012',Y,'digit partitions for one-role existentials since 0.65','0.65 起对单一角色的存在式按数位分组')
row('Reading subsumers from node labels','从节点标记读取父类','msh2009,glimm2012',Y)
row('Clustering','聚类','thp2007',N)
row('Completely defined concepts','completely defined 概念','thp2007',N)
row('Property classification','属性分类','glimm2012',N)

sec('ABoxes and query answering','ABox 与查询回答')
row('Setting the ABox aside in classification','分类时搁置 ABox','',Y,'justified by a theorem','有定理保证')
row('Precompletion (rules on individuals first, then test each alone)','precompletion（先在个体上应用规则，再逐个测试）','baadernutt2003',N)
row('Individual pseudo-models for instance retrieval','个体伪模型用于实例检索','steigmiller-phd',N)
row('ABox summarization and refinement','ABox 摘要与细化','sher',P,'one individual per type gives a candidate model; no refinement','每个类型取一个个体得到候选模型；没有细化')
row('Query rewriting (DL-Lite, OWL QL)','查询重写','dllite,obda',N)
row('Datalog materialization (OWL RL)','datalog 物化','omqa',N)
row('Lower and upper bounds with a datalog engine','datalog 上下界','pagoda',N)

sec('Beyond one tableau','超出单一 tableau')
row('EL and consequence-based saturation','EL 与基于推论的饱和','elk,tenacucala2021sroiq',P,'checked proofs and witnesses for functional and universal restrictions','经检查的证明、函数角色及全称限制的见证')
row('Coupling tableau with saturation','tableau 与饱和耦合','coupling',N)
row('Reduction to disjunctive datalog','归约到析取 datalog','kaon2',N)
row('Module extraction and modular combination','模块抽取与组合','modularity,more',N)
row('Incremental reasoning','增量推理','dred',N)
row('Parallel branches and tests inside the reasoner','推理机内部并行','konclude,largescale',D,'experiments only: satisfiability tests 3 to 5 times faster with a persistent KB; not released','仅实验：知识库持久化后可满足性测试快 3 到 5 倍；未发布')
row('GPU acceleration','GPU 加速','largescale',N,'measured on EL saturation prototypes: not worth it','在 EL 饱和原型上测过：不值得')
row('Justifications and proofs for users','面向用户的解释与证明','explain',N,'certificates and counter-models, no justifications','有证书与反模型，无 justification')

sec('Choosing strategies and correctness','策略选择与正确性')
row('Heuristic selection per ontology, portfolios, learning','按本体选启发式、portfolio、学习','mlheuristics',N,'one retry with plain order','仅换原始顺序重试一次')
row('Checking answers: certificates and models','答案检查：证书与模型','certalg',Y)
row('Verified reasoner (soundness and completeness proved)','完全验证的推理机','verifiedalc,vel',P,'soundness by checking; completeness unproved','可靠性靠检查；完备性未证')

own = [('Scan memory in the rule finder','规则查找的扫描记忆'),('Incremental graph view, proof rebuilt once','增量视图，证明只重建一次'),
 ('Indexed model checker proved equivalent','证明等价的索引化模型检查器'),('Sleeping individuals','个体休眠'),
 ('Skipping axioms no node can violate','跳过不可能被违反的公理'),('Early clash between an existential and a universal','存在与全称之间的提前冲突'),
 ('Existential met by a propositionally true filler','邻居命题上满足即视为满足存在限制'),('Data value counting by pigeonhole','数据值的鸽笼计数'),
 ('Label hash set in compiled code only','仅编译代码中使用标记哈希集'),('Dropping top-role tautologies','丢弃顶角色恒真公理'),
 ('Removing duplicates in one pass with a hash set','用哈希集一次遍历去重'),
 ('Large DifferentIndividuals sets as binary digits on fresh names','大规模 DifferentIndividuals 改用新名字上的二进制位编码'),
 ('An edge to an existing individual instead of a new successor merged into it','直接连边到已有个体，不建后继再合并'),
 ('An assertion about an individual checked at its node only','个体断言只在它自己的节点上检查'),
 ('One shared short object per name, so names compare by pointer','每个名字一个共享的短对象，按指针比较'),
 ('Role inclusions and transitivity checked along adjacency rows','沿邻接行检查角色包含与传递性'),
 ('Transitive completion and inverse-role checks over neighbors only','传递边补全与逆角色核验只看节点的邻居'),
 ('Satisfiability of many names in one search, group size chosen by measured cost','一次搜索判定多个名字的可满足性，组大小按实测代价选择')]

TAG = {
 'Lexical normalization and simplification':'0.1.0', 'Lazy unfolding':'0.2.0', 'Concept absorption':'0.6.0',
 'Role (domain) absorption':'0.6.0', 'Range absorption':'0.6.0', 'Nominal absorption':'0.5.0', 'Definition recovery (two inclusions as one definition)':'0.20.0',
 'Elimination of transitivity and role chains':'0.13.0', 'Ancestor equality and pairwise blocking':'0.4.0', 'Anywhere blocking':'0.24.0',
 'NN rule for nominals with inverses and counting':'0.12.0', 'Boolean constraint propagation':'0.18.0', 'Backjumping':'0.9.0',
 'Disjunct ordering heuristics (frequency, size, depth)':'0.18.0', 'Activity or learning based ordering':'0.23.0',
 'Conflict (no-good) learning':'0.24.0', 'Rule scheduling with a ToDo list':'0.19.0', 'Satisfiability status caching':'0.11.0',
 'Unsatisfiability caching with dependencies':'0.24.0', 'Completion graph caching and reuse':'0.38.0',
 'Cheap state saving and restoring':'0.3.0', 'Indexed rule triggers and axioms':'0.7.0', 'Enhanced traversal (top and bottom search)':'0.29.0',
 'Told subsumers':'0.11.0', 'Classification in definition order':'0.29.0', 'Pseudo-model merging':'0.11.0', 'Model-based pruning, known and possible subsumers':'0.7.0',
 'Reading subsumers from node labels':'0.31.0', 'Setting the ABox aside in classification':'0.28.0', 'ABox summarization and refinement':'0.59.0',
 'Checking answers: certificates and models':'0.1.0', 'Verified reasoner (soundness and completeness proved)':'0.1.0',
 'EL and consequence-based saturation':'0.49.0'}
OWNTAG = ['0.19.0','0.22.0','0.11.0','0.24.0','0.29.0','0.24.0','0.35.0','0.26.0','0.32.0','0.35.0','0.39.0',
          '0.41.0','0.38.0','0.38.0','0.30.0','0.36.0','0.47.0','0.48.0']
assert len(own) == len(OWNTAG)
def tagtex(v): return '\\texttt{v%s}' % v if v else ''

tot = collections.Counter(r[3] for s in S for r in s[2])
assert {r[0] for s in S for r in s[2] if r[3] in (Y,P)} == set(TAG)
here = top / 'course'
for lang, i in (('en',0),('zh',1)):
    en = lang=='en'
    o = ['% Both editions of this table change together.']
    o.append('\\appendix\n\\section{%s}' % ('Catalogue of optimization techniques' if en else '优化技术清单'))
    n = sum(tot.values())
    o.append(('The %d techniques below were collected from the surveys and papers cited; the list is not exhaustive. Status of Dali at version VERSION: %d implemented, %d partly, %d tried and left off, %d not implemented. The tag is the first version with the technique, in full or in part; it is blank when Dali does not have it. The reference names a source that describes the technique, not necessarily its inventor; many were checked for bibliographic data only.' if en else
      '下列 %d 项技术收集自所引综述与论文，并非穷尽。Dali VERSION 版的状态：已实现 %d 项，部分实现 %d 项，试过未启用 %d 项，未实现 %d 项。tag 列是最早（完整或部分）具备该技术的版本，没有的留空。所标文献是介绍该技术的来源，不一定是原创者；其中不少只核对过书目信息。').replace('VERSION', version) % (n,tot[Y],tot[P],tot[D],tot[N]))
    for sen, szh, rows in S:
        o.append('\\subsection{%s}' % (sen if en else szh))
        o.append('\\begin{longtable}{@{}>{\\raggedright\\arraybackslash}p{4.8cm}p{1.6cm}p{1.3cm}>{\\raggedright\\arraybackslash}p{3.9cm}p{1.8cm}@{}}\n\\toprule %s\\\\ \\midrule\\endhead' %
                 ('Technique & Dali & Tag & Remark & Source' if en else '技术 & Dali & tag & 说明 & 来源'))
        for ren, rzh, ref, st, ne, nz in rows:
            o.append('%s & %s & %s & %s & %s\\\\' % (ren if en else rzh, mark[lang][st], tagtex(TAG.get(ren)), ne if en else nz, '\\cite{%s}' % ref if ref else '---'))
        o.append('\\bottomrule\n\\end{longtable}')
    o.append('\\subsection{%s}' % ('Engineering particular to Dali' if en else 'Dali 特有的工程优化'))
    o.append('Not found under these names in the sources above; some surely exist elsewhere in other forms.' if en else '在上述来源中没有以这些名称出现；其中一些在别处肯定有其他形式。')
    o.append('\\begin{itemize}')
    o += ['\\item %s (%s)' % (a if en else b, tagtex(v)) for (a,b),v in zip(own, OWNTAG)]
    o.append('\\end{itemize}')
    (here/lang/'lectures'/'a1-catalogue.tex').write_text('\n'.join(o)+'\n')
print(sum(tot.values()), dict(tot))
