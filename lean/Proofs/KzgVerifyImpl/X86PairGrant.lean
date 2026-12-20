import Proofs.KzgVerifyImpl.X86Join
import Proofs.KzgVerifyImpl.PairAccess
import Proofs.BlsCoreVerifyPoint.X86PairGrant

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

open Crypto.BlsPairingCheck (Pair)
open Crypto.BlsPairingCheck.X86_64 (buffers SamePublic)

variable {xs : List Pair}

structure PairInput (l : Layout) (arg : Input) (fast : Bool) (base : Val)
    (a s : Cpu) (xs : List Pair) : Prop where
  arrived : Launched l arg fast base a s .pairing
  data : Ready l (memory s) arg
  packetEq : packet l (memory s) = xs

theorem Launched.pairInput (h : Launched l arg fast base a s .pairing) : PairInput l arg fast base a s (packet l (memory s)) :=
  ⟨h,AfterCount.ready h.data,rfl⟩

theorem PairInput.buffers_eq (h : PairInput l arg fast base a s xs) : buffers s = l.check := by
  have args := h.arrived.regs.actual
  have two := h.data.count
  unfold buffers
  rw [args.1,args.2.1,args.2.2]
  change BlsPairingCheck.Layout.mk _ _ _ ((memory s).read64 l.pairs).toNat = _
  rw [two]
  rfl

theorem PairInput.input (h : PairInput l arg fast base a s xs) : BlsPairingCheck.Input l.check (memory s) xs := by
  rw [← h.packetEq]
  exact h.data.input

theorem PairInput.same (h : PairInput l arg fast base a s xs) (j : PairInput l arg fast base b t xs)
    (same : (a.regs.get .rsp) = (b.regs.get .rsp)) : SamePublic s t := by
  have left := h.arrived.regs
  have right := j.arrived.regs
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨left.pc.trans right.pc.symm,left.sp.trans ((congrArg Stack.child eq).trans right.sp.symm),
    left.link.trans right.link.symm,h.buffers_eq.trans j.buffers_eq.symm⟩

theorem PairInput.stack_eq (h : PairInput l arg fast base a s xs) :
    (Crypto.BlsPairingCheck.X86_64.stack s).full = Crypto.HMACSHA256.stackRegion (stack a).child 3688 := by
  unfold Crypto.BlsPairingCheck.X86_64.stack
  rw [h.arrived.regs.sp]
  rfl

open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]

open Crypto.BlsPairingCheck.X86_64 (Begin Inputs Site AffineData GroupData FinalData OneData Placed CodeFixed)

/-- Read/write permissions, loaded images, constants and alignment at the final call. -/
structure PairSite (l : Layout) (k : Stack) (auth : Authority) (s : Cpu) : Prop where
  access : PairAccess l k (CanRead auth) (CanWrite auth)
  returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  stackAligned : (Crypto.BlsPairingCheck.X86_64.stack s).child.toNat % 16 = 8
  placed : Crypto.BlsPairingCheck.X86_64.Placed s s auth
  code : CodeFixed l.check s
  targets : ∀ site : Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : Site, canonical (site.linkValue s.rip) = true
  affine : AffineData s auth l.check
  group : GroupData s auth l.check
  final : FinalData s auth l.check
  one : OneData s auth l.check

theorem PairInput.begin (p : Entry l arg base hasADX auth a) (h : PairInput l arg hasADX base a s xs)
    (r : PairSite l (stack a) auth s) : Begin s auth := by
  have v := p.space
  have d : 3688 ≤ (stack a).depth := Nat.le_refl _
  have land := h.arrived.regs
  refine ⟨?_,r.placed,?_,r.stackAligned,?_,land.live,r.targets,r.links,?_⟩
  · rw [h.buffers_eq,h.stack_eq]
    exact r.access.check v d
  · change 3688 ≤ (s.regs.get .rsp).toNat
    rw [land.sp]
    exact Stack.available v.room
  · rw [h.buffers_eq];exact r.code
  · refine ⟨?_,?_,?_,?_⟩
    · rw [land.sp]
      change (stack a).returnSlot.Valid
      exact return_valid v.room
    · rw [land.sp,h.buffers_eq,h.stack_eq]
      exact v.safe_link d
    · rw [land.sp]
      exact fun z hit => r.access.reads z (.inr (.inr (Stack.link_in v.room z hit)))
    · exact r.returnTarget

theorem PairInput.inputs (h : PairInput l arg fast base a s xs) (r : PairSite l (stack a) auth s) :
    Inputs s auth (Crypto.BlsPairingCheck.X86_64.buffers s) xs := by
  rw [h.buffers_eq]
  exact ⟨⟨h.input,r.affine,r.group⟩,r.final,r.one⟩

#print axioms Launched.pairInput
#print axioms PairInput.buffers_eq
#print axioms PairInput.input
#print axioms PairInput.same
#print axioms PairInput.stack_eq
#print axioms PairInput.begin
#print axioms PairInput.inputs

end Crypto.Kzg.VerifyImpl.X86_64.Stages
