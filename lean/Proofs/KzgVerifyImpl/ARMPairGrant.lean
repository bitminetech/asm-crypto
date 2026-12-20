import Proofs.KzgVerifyImpl.ARMJoin
import Proofs.KzgVerifyImpl.PairAccess
import Proofs.BlsCoreVerifyPoint.ARMPairGrant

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

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.ARM64 (buffers SamePublic)

variable {xs : List Pair}

structure PairInput (l : Layout) (arg : Input) (base : Address)
    (a s : State) (xs : List Pair) : Prop where
  arrived : Launched l arg base a s .pairing
  data : Ready l (memory s) arg
  packetEq : packet l (memory s) = xs

theorem Launched.pairInput (h : Launched l arg base a s .pairing) : PairInput l arg base a s (packet l (memory s)) :=
  ⟨h,AfterCount.ready h.data,rfl⟩

theorem PairInput.buffers_eq (h : PairInput l arg base a s xs) : buffers s = l.check := by
  have args := h.arrived.regs.actual
  have two := h.data.count
  unfold buffers
  rw [args.1,args.2.1,args.2.2]
  change BlsPairingCheck.Layout.mk _ _ _ ((memory s).read64 l.pairs).toNat = _
  rw [two]
  rfl

theorem PairInput.input (h : PairInput l arg base a s xs) : BlsPairingCheck.Input l.check (memory s) xs := by
  rw [← h.packetEq]
  exact h.data.input

theorem PairInput.same (h : PairInput l arg base a s xs) (j : PairInput l arg base b t xs)
    (same : (a.sp) = (b.sp)) : SamePublic s t := by
  have left := h.arrived.regs
  have right := j.arrived.regs
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨left.pc.trans right.pc.symm,left.sp.trans ((congrArg Stack.child eq).trans right.sp.symm),
    left.link.trans right.link.symm,h.buffers_eq.trans j.buffers_eq.symm⟩

theorem PairInput.stack_eq (h : PairInput l arg base a s xs) :
    (Crypto.BlsPairingCheck.ARM64.stack s).full = Crypto.HMACSHA256.stackRegion (stack a).child 3856 := by
  unfold Crypto.BlsPairingCheck.ARM64.stack
  rw [h.arrived.regs.sp]
  rfl


open Crypto.BlsPairingCheck.ARM64 (Begin Inputs Site AffineData GroupData FinalData OneData programAt)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (s : State) : Prop where
  access : PairAccess l k (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  stackAligned : (Crypto.BlsPairingCheck.ARM64.stack s).child.toNat % 16 = 0
  placed : ∀ i, (programAt s.pc i).CodeLoaded s.mem
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 4 = 0
  aligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  affine : AffineData s l.check
  group : GroupData s l.check
  final : FinalData s l.check
  one : OneData s l.check

theorem PairInput.begin (p : Entry l arg base a) (h : PairInput l arg base a s xs)
    (r : PairSite l (stack a) s) : Begin s := by
  have v := p.space
  have d : 3856 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.regs
  refine ⟨?_,r.placed,?_,r.stackAligned,land.live,r.links,r.aligned,⟨r.returnAligned⟩⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3856 ≤ (s.sp).toNat
    rw [land.sp]
    exact Stack.available v.room

theorem PairInput.inputs (h : PairInput l arg base a s xs) (r : PairSite l (stack a) s) :
    Inputs s (Crypto.BlsPairingCheck.ARM64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms Launched.pairInput
#print axioms PairInput.buffers_eq
#print axioms PairInput.input
#print axioms PairInput.same
#print axioms PairInput.stack_eq
#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.Kzg.VerifyImpl.ARM64.Stages
