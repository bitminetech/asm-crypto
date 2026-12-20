import Proofs.KzgVerifyImpl.RISCVJoin
import Proofs.KzgVerifyImpl.PairAccess
import Proofs.BlsCoreVerifyPoint.RISCVPairGrant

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

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.RISCV64 (buffers SamePublic)

variable {xs : List Pair}

structure PairInput (l : Layout) (arg : Input) (base : Addr)
    (a s : CPU) (xs : List Pair) : Prop where
  arrived : Launched l arg base a s .pairing
  data : Ready l (memory s) arg
  packetEq : packet l (memory s) = xs

theorem Launched.pairInput (h : Launched l arg base a s .pairing) : PairInput l arg base a s (packet l (memory s)) :=
  ⟨h,AfterCount.ready h.data,rfl⟩

theorem PairInput.buffers_eq (h : PairInput l arg base a s xs) : buffers s = l.check := by
  have args := h.arrived.regs.actual
  have two := h.data.count
  unfold buffers
  erw [args.1,args.2.1,args.2.2]
  change BlsPairingCheck.Layout.mk _ _ _ ((memory s).read64 l.pairs).toNat = _
  rw [two]
  rfl

theorem PairInput.input (h : PairInput l arg base a s xs) : BlsPairingCheck.Input l.check (memory s) xs := by
  rw [← h.packetEq]
  exact h.data.input

theorem PairInput.same (h : PairInput l arg base a s xs) (j : PairInput l arg base b t xs)
    (same : (a.reg 2#5) = (b.reg 2#5)) : SamePublic s t := by
  have left := h.arrived.regs
  have right := j.arrived.regs
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨left.pc.trans right.pc.symm,left.sp.trans ((congrArg Stack.child eq).trans right.sp.symm),
    left.link.trans right.link.symm,h.buffers_eq.trans j.buffers_eq.symm⟩

theorem PairInput.stack_eq (h : PairInput l arg base a s xs) :
    (Crypto.BlsPairingCheck.RISCV64.stack s).full = Crypto.HMACSHA256.stackRegion (stack a).child 3952 := by
  unfold Crypto.BlsPairingCheck.RISCV64.stack
  erw [h.arrived.regs.sp]
  rfl

open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
variable {sc rc : BorrowScope}

open Crypto.BlsPairingCheck.RISCV64 (Begin Inputs Site AffineData GroupData FinalData OneData Placed CodeFixed)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (sc : BorrowScope) (s : CPU) : Prop where
  access : PairAccess l k (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  stackAligned : (Crypto.BlsPairingCheck.RISCV64.stack s).child.toNat % 16 = 0
  placed : Crypto.BlsPairingCheck.RISCV64.Placed s s
  code : CodeFixed l.check s
  perm : ScopedPermissions sc s.mem
  links : ∀ site : Site, (site.linkValue s.pc).toNat % 2 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  affine : AffineData s sc l.check
  group : GroupData s sc l.check
  final : FinalData s sc l.check
  one : OneData s sc l.check

theorem PairInput.begin (p : Entry l arg base a) (h : PairInput l arg base a s xs)
    (r : PairSite l (stack a) sc s) : Begin s sc := by
  have v := p.space
  have d : 3952 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.regs
  refine ⟨?_,r.placed,?_,r.stackAligned,?_,r.perm,r.links,⟨r.returnAligned⟩⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3952 ≤ (s.reg 2#5).toNat
    rw [land.sp]
    exact Stack.available v.room
  · rw [h.buffers_eq];exact r.code

theorem PairInput.inputs (h : PairInput l arg base a s xs) (r : PairSite l (stack a) sc s) :
    Inputs s sc (Crypto.BlsPairingCheck.RISCV64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms Launched.pairInput
#print axioms PairInput.buffers_eq
#print axioms PairInput.input
#print axioms PairInput.same
#print axioms PairInput.stack_eq
#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
