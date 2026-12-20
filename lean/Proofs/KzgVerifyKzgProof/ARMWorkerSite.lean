import Proofs.KzgVerifyImpl.ARMJourney
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}


structure VerifierSite (l : Layout) (arg : Input) (base : Address) (a : State) : Prop where
  aligned : a.spAligned = true
  frame : (a.sp - 96#64) &&& 15#64 = 0#64
  save : ∀ i : Fin 12, a.mem.canWrite (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  read : ∀ i : Fin 12, a.mem.canRead (a.sp-96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  header : a.mem.canWrite l.pairs 8 = true
  image : ∀ s, Effect l (stack a) (memory a) (memory s) → (imageAt base .wrapper).CodeLoaded s.mem
  materials : Materials l base a
  pad : PadRights l a
  negY : ∀ {s}, Launched l arg base a s .negY → NegSite (negBase base) s
  canonY : ∀ {s}, Launched l arg base a s .canonY → CanonSite (canonBase base) s
  mulP : ∀ {s}, Launched l arg base a s .mulP → MulPSite (mulPBase base) s
  addP : ∀ {s}, Launched l arg base a s .addP → AddPSite (addPBase base) s
  negH : ∀ {s}, Launched l arg base a s .negH → FlipSite (flipBase base) s
  negZ : ∀ {s}, Launched l arg base a s .negZ → NegSite (negBase base) s
  canonZ : ∀ {s}, Launched l arg base a s .canonZ → CanonSite (canonBase base) s
  mulQ : ∀ {s}, Launched l arg base a s .mulQ → MulQSite (mulQBase base) s
  addQ : ∀ {s}, Launched l arg base a s .addQ → AddQSite (addQBase base) s
  pairing : ∀ {s}, Launched l arg base a s .pairing → PairSite l (stack a) s

theorem VerifierSite.setup (g : VerifierSite l arg base a) (space : Space l (stack a))
    (data : Operands l (memory a) arg) (regs : EntryRegs l base a) :
    Setup l arg base a := by
  exact ⟨⟨space,data,regs,g.aligned,g.frame,g.save,g.read,g.header,g.image⟩,
    g.materials,g.pad,g.negY,g.canonY,g.mulP,g.addP,g.negH,g.negZ,g.canonZ,g.mulQ,g.addQ,g.pairing⟩

#print axioms VerifierSite.setup

end Crypto.Kzg.VerifyImpl.ARM64.Stages
