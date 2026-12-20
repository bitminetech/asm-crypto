import Proofs.KzgVerifyImpl.RISCVJourney
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : CPU}

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents Observation)
variable {sc : BorrowScope}

structure VerifierSite (l : Layout) (arg : Input) (base : Addr) (sc : BorrowScope) (a : CPU) : Prop where
  aligned : a.reg 1 &&& ~~~(1#64) = a.reg 1
  save : ∀ slot ∈ frameSlots,
    (Access.write (reservedStack a 0 + savedOffset 0 slot) .double).permitted a.mem = true
  restore : ∀ slot ∈ frameSlots,
    (Access.read ((stack a).body + savedOffset 0 slot) .double).permitted a.mem = true
  header : (Access.write l.pairs .double).permitted a.mem = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeLoadedAt base s
  code : ∀ s, Effect l (stack a) (memory a) (memory s) → CodeGrants riscvInstructions base s
  materials : Materials l base a
  pad : PadRights l a
  negY : ∀ {s}, Launched l arg base a s .negY → NegSite (negBase base) s
  canonY : ∀ {s}, Launched l arg base a s .canonY → CanonSite (canonBase base) s
  mulP : ∀ {s}, Launched l arg base a s .mulP → MulPSite s
  addP : ∀ {s}, Launched l arg base a s .addP → AddPSite s
  negH : ∀ {s}, Launched l arg base a s .negH → FlipSite s
  negZ : ∀ {s}, Launched l arg base a s .negZ → NegSite (negBase base) s
  canonZ : ∀ {s}, Launched l arg base a s .canonZ → CanonSite (canonBase base) s
  mulQ : ∀ {s}, Launched l arg base a s .mulQ → MulQSite s
  addQ : ∀ {s}, Launched l arg base a s .addQ → AddQPlaced base s
  pairing : ∀ {s}, Launched l arg base a s .pairing → PairSite l (stack a) sc s

theorem VerifierSite.setup (g : VerifierSite l arg base sc a) (space : Space l (stack a))
    (data : Operands l (memory a) arg) (regs : EntryRegs l base a) :
    Setup l arg base sc a := by
  exact ⟨⟨space,data,regs,g.aligned,g.save,g.restore,g.header,g.image,g.code⟩,
    g.materials,g.pad,g.negY,g.canonY,g.mulP,g.addP,g.negH,g.negZ,g.canonZ,g.mulQ,g.addQ,g.pairing⟩

#print axioms VerifierSite.setup

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
