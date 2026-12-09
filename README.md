# Artifact for "Interactive Programming with Algebraic Effect Handlers and Holes"

This repository contains the artifact accompanying the paper. It has two parts:

- **[agda-mech/](agda-mech/)** — Agda mechanization of the metatheory (definitions, lemmas, and theorems of the paper's appendix), checked with `--safe`.
- **[effhole/](effhole/)** — EffHole, a prototype implementation of the language: a Haskell backend and a VS Code extension for hole-driven interactive programming.

This README consists of three parts: (1) a *Getting Started Guide*, (2) an *Overview of Claims*, and (3) *Step-by-Step Instructions* for evaluating each claim.

## 1. Getting Started Guide

Because the artifact has many dependencies and building everything from scratch takes a long time, we provide a VirtualBox VM image (`.ova`) with this repository and all dependencies pre-installed and pre-built. To keep the setup within the 30-minute budget of the kick-the-tyres phase, we recommend using the VM. A manual-setup alternative is described in §1.2.

### 1.1 Option A: Virtual machine (recommended)

1. Install **Oracle VirtualBox** (version 7.0 or later) from <https://www.virtualbox.org/wiki/Downloads>. The image was generated and tested with VirtualBox 7.0 on Ubuntu 24.04 and Windows 10.
2. In VirtualBox, choose *File → Import Appliance* and select the downloaded `.ova` file.
3. Log in with username `artifact` and password `artifact`.
4. The repository is at `~/Desktop/effhole-artifact`. Agda 2.8.0, the Agda standard library 2.3, Stack, VS Code, and the EffHole VS Code extension are all pre-installed, and the backend is pre-built.

Inside the VM, run the commands of §1.3 directly from the repository root — no further setup is needed.

### 1.2 Option B: Manual setup

| Component | Toolchain |
|---|---|
| agda-mech | Agda 2.8.0, Agda standard library 2.3 |
| effhole backend | [Stack](https://docs.haskellstack.org/) |
| effhole extension | VS Code (the bundled `.vsix`; Node.js/npm are needed only for extension *development*) |

#### Stack

Install Stack following <https://docs.haskellstack.org/en/stable/>, e.g.:

```bash
curl -sSL https://get.haskellstack.org/ | sh
```

The first `make backend` downloads GHC and all Haskell dependencies and compiles them; expect this to take **about 15 minutes**.

#### Agda 2.8.0 and the standard library 2.3

Install Agda 2.8.0 in one of the following ways:

- a prebuilt binary from the [Agda 2.8.0 release](https://github.com/agda/agda/releases/tag/v2.8.0), or
- from source: `stack install Agda-2.8.0` (this takes a while)

Then install the Agda standard library 2.3 and register it as a default library:

```bash
# download and unpack https://github.com/agda/agda-stdlib/archive/v2.3.tar.gz
mkdir -p ~/.agda
echo "/path/to/agda-stdlib-2.3/agda-stdlib.agda-lib" >> ~/.agda/libraries
echo "standard-library" >> ~/.agda/defaults
```

#### VS Code and the EffHole extension

1. Install VS Code from <https://code.visualstudio.com>.
2. Install the bundled extension [`effhole-0.0.5-new.vsix`](effhole-0.0.5-new.vsix), either from the command line:

   ```bash
   code --install-extension effhole-0.0.5-new.vsix
   ```

   or in the UI: *Extensions* view → `⋯` menu → *Install from VSIX…*.

### 1.3 Basic testing (about 15–30 minutes with the VM)

Run everything from the repository root, which contains a `Makefile` with the following targets.

#### 1. Check the Agda mechanization

```bash
make agda
```

This runs `agda Main.agda` in [agda-mech/](agda-mech/), which type-checks the whole mechanization. It takes about half a minute on a typical laptop. The expected result is a series of `Checking …` lines ending with `Checking Main`, with **no errors**.

#### 2. Build and run the EffHole backend, and try the language in VS Code

```bash
make backend
```

This runs `stack build` (a no-op in the VM, where everything is pre-built) and then `stack run -- http --port 8081`, starting the HTTP service on port 8081. Leave this terminal open while using the editor. If port 8081 is taken, run `make backend PORT=<other-port>` and adjust the `effhole.serverUrl` setting accordingly (see [effhole/README.md](effhole/README.md)).

Then:

1. Open the folder [effhole/examples/](effhole/examples/) in VS Code.
2. Open any `.effhole` file and run the **Run effhole** command from the Command Palette (or press F5 in the editor).
3. A webview opens showing the result, and the hole context.

If both steps above succeed, the artifact is fully functional and you can proceed to the detailed evaluation in §3.

## 2. Overview of Claims

### Claims supported by the artifact

1. **Metatheory of the paper's appendix.** All definitions, lemmas, and theorems of the appendix are mechanized in Agda in [agda-mech/](agda-mech/), including the small-step operational semantics, the substitution and commutativity lemmas, confluence, and the fill-and-resume safety theorem. Everything is checked with `{-# OPTIONS --safe #-}`; the only axiom used is function extensionality from the standard library, passed as an explicit module parameter (no postulates). The claim-to-code correspondence is indexed in [agda-mech/README.md](agda-mech/README.md). This claim is supported by a successful run of `make agda` (§3.1).

2. **The language is implementable and usable interactively.** [effhole/](effhole/) provides a working prototype: a Haskell backend implementing parsing, elaboration, evaluation and simplification of the language, and a VS Code extension implementing hole-driven interactive programming on top of it. The example programs in [effhole/examples/](effhole/examples/) include the original tasks of the user study in Section 5 (the `task*.effhole` files) and a guided tutorial demonstrating the features of the language. This claim is supported by running the examples through the backend and extension (§3.2).

### Claims not supported by the artifact

- **Empirical study of Section 5.** The user study presented in Section 5 of the paper is not part of this artifact. (The original tasks from that study are included in [effhole/examples/](effhole/examples/) — the `task*.effhole` files — as example programs.)
- **Robustness and performance of the prototype.** The EffHole implementation is a research prototype: it makes no performance guarantees and may still contain bugs. The example programs under [effhole/examples/](effhole/examples/) have been tested and are expected to work as described in the paper. The artifact includes no benchmarks.

## 3. Step-by-Step Instructions

### 3.1 Claim: the metatheory of the appendix holds

Run, from the repository root:

```bash
make agda
```

- **Expected output:** Agda prints `Checking …` for each module (`Syntax`, `Subst`, `Semantics`, `Scope`, `Confluence`, `Filling`, `Main`) and finishes with exit code 0 and no errors. On a typical laptop this takes about 20–30 seconds.
- **What to look for:** the individual lemmas and theorems can be cross-checked against the appendix using the *Index of names* in [agda-mech/README.md](agda-mech/README.md), which maps each statement of the paper to the corresponding Agda file and line. Since every file is checked with `--safe`, all proofs are fully machine-checked with no postulates beyond the explicit extensionality module parameter.

### 3.2 Claim: the language prototype works

Run:

```bash
make backend
```

and open [effhole/examples/](effhole/examples/) in VS Code with the EffHole extension installed (§1). Then, for any `.effhole` file, invoke **Run effhole**.

- The task files `task1.effhole`–`task6.effhole` in the root of [effhole/examples/](effhole/examples/) are the original tasks of the user study in Section 5 of the paper. [effhole/examples/tutorial/](effhole/examples/tutorial/) is a guide of the language which walks through the most important concepts and syntax and demonstrates the simplification feature.
- For each file the extension renders a webview with the elaborated program, its evaluation (or normalization) result, the current hole context, and when `effhole.step` is enabled the step-by-step reduction trace. Each example runs in a few seconds at most.
