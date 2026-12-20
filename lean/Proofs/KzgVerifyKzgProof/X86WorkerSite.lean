import Proofs.KzgVerifyImpl.X86Journey
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

structure VerifierSite (l : Layout) (arg : Input) (base : Val) (auth : Authority) (a : Cpu) : Prop where
  canonicalLink : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true
  save : ∀ i < 6, ∀ p, DataByte ⟨true, a.regs.get .rsp - BitVec.ofNat 64 (8 * (i+1)),8⟩ p →
    canonical p = true ∧ auth.writable p
  restore : ∀ i ≤ 6, ∀ p, DataByte ⟨false, (stack a).body + 8#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ auth.readable p
  push : ∀ p, DataByte ⟨true,(stack a).child,8⟩ p → canonical p = true ∧ auth.writable p
  header : ∀ p, DataByte ⟨true,l.pairs,8⟩ p → canonical p = true ∧ auth.writable p
  targets : ∀ site : CallSite, canonical (site.target hasADX base) = true
  code : CodeAuthority (bytes hasADX) base auth
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → loaded (bytes hasADX) base s
  materials : Materials l base auth a
  pad : PadRights l auth
  negY : ∀ {s}, Launched l arg hasADX base a s .negY → NegSite (negBase hasADX base) auth s
  canonY : ∀ {s}, Launched l arg hasADX base a s .canonY → CanonSite (canonBase hasADX base) auth s
  mulP : ∀ {s}, Launched l arg hasADX base a s .mulP → MulPGrant hasADX base auth s
  addP : ∀ {s}, Launched l arg hasADX base a s .addP → AddPGrant hasADX base auth s
  negH : ∀ {s}, Launched l arg hasADX base a s .negH → FlipSite auth s
  negZ : ∀ {s}, Launched l arg hasADX base a s .negZ → NegSite (negBase hasADX base) auth s
  canonZ : ∀ {s}, Launched l arg hasADX base a s .canonZ → CanonSite (canonBase hasADX base) auth s
  mulQ : ∀ {s}, Launched l arg hasADX base a s .mulQ → MulQSite (mulQBase hasADX base) auth s
  addQ : ∀ {s}, Launched l arg hasADX base a s .addQ → AddQSite (addQBase hasADX base) auth s
  pairing : ∀ {s}, Launched l arg hasADX base a s .pairing → PairSite l (stack a) auth s

theorem VerifierSite.setup (g : VerifierSite l arg base auth a) (space : Space l (stack a))
    (data : Operands l (memory a) arg) (regs : EntryRegs l base a) (link : Link l a) :
    Setup l arg base auth a := by
  exact ⟨⟨space,data,regs,link,g.save,g.restore,g.push,g.header,g.targets,g.code,g.image⟩,
    g.materials,g.pad,g.negY,g.canonY,g.mulP,g.addP,g.negH,g.negZ,g.canonZ,g.mulQ,g.addQ,g.pairing⟩

#print axioms VerifierSite.setup

end Crypto.Kzg.VerifyImpl.X86_64.Stages
