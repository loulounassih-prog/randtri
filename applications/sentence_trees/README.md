# How many groups of words end at once?

In *“the cat that chased the mouse that ate the cheese sleeps”*, five groups end between *cheese* and *sleeps*. A sentence is a tree, and the number of groups that end or begin between two words is the degree of a vertex in the triangulations of our paper. The theory says that such a number has a **geometric tail**: each extra group costs the same factor. What is this factor in real languages?

**Data.** The Parallel Universal Dependencies treebanks: the same 1,000 sentences in 21 languages, with their grammatical trees. A group is a word with everything that depends on it.

![figure](results/figure.png)

*(a) Share of the gaps between two words where at least k groups end (French) or begin (Japanese). Straight lines on this scale are geometric tails. (b) The two ratios for each language. Grey dots: the same trees with their words in a random order.*

## Findings

1. **The tail is geometric**, as predicted: in French, each extra group that ends has probability 0.375 (95% interval 0.36 to 0.39), and the curve stays close to a line up to 7 groups.
2. **Each language piles up on one side.** Groups end together in Arabic, French or Thai, and begin together in Japanese, Korean or Turkish. The ratio of the other side is smaller, by a factor from 1.8 (Chinese) to 18 (Korean). Finnish is nearly symmetric.
3. **Languages do not avoid piles.** With the same trees and a random word order, the ratio lies between 0.17 and 0.26 on both sides. Every language but Finnish exceeds its own value on its preferred side.

Finding 2 is the well-known opposition between head-initial and head-final languages, seen through one number per side. We have not found this measure elsewhere, but close ones exist, such as the number of nested dependencies between two words ([Kahane, Yan and Botalla, 2017](https://aclanthology.org/W17-6510/)).

## Limits

The sentences are translations, mostly from English. The trees follow one annotation scheme; with the constituent trees of the Penn Treebank, the ratio for English is 0.61 instead of 0.30, because groups are defined differently. Ratios are comparable between languages, not between schemes.

## Run

```bash
python run.py            # downloads the 21 treebanks once (40 MB), about 1 minute
```

Data: [Universal Dependencies](https://universaldependencies.org), PUD treebanks, CC BY-SA 3.0. They are not copied here.
