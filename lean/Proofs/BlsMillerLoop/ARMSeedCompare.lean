import Proofs.BlsMillerLoop.ARMSeedResult

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.BlsG1Neg.ARM64 (pairEventsSeries)
open Crypto.BlsFp12CyclotomicPow.ARM64 (writeZeroEvents)

structure SeedPublic (s t : Arm64.State) : Prop where
  same : s.pc = t.pc
  stack : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  cursor : s.readReg64 .x25 = t.readReg64 .x25

variable {s t : Arm64.State}

theorem SeedPublic.dest (h : SeedPublic s t) (acc : Bool) :
    seedDest acc s = seedDest acc t := by
  cases acc
  · exact congrArg (· + 480#64) h.cursor
  · exact h.output

theorem SeedPublic.after {u v : Arm64.State} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.x19.trans (h.output.trans q.kept.x19.symm),
    p.kept.x25.trans (h.cursor.trans q.kept.x25.symm)⟩

theorem SeedPublic.xy (h : SeedPublic s t) :
    xyEvents s = xyEvents t := by
  have front : decodedEvents (xySetup) s = decodedEvents (xySetup) t := by
    have pc := h.same
    have sp := h.stack
    cases s
    cases t
    simp only at pc sp
    subst_vars
    rfl
  unfold xyEvents xyStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,srca,dsta⟩ := prepare_xy s
  obtain ⟨b,srcb,dstb⟩ := prepare_xy t
  have k := h.after a b
  have se := srca.trans (h.cursor.trans srcb.symm)
  have de := dsta.trans ((congrArg (· + 288#64) h.cursor).trans dstb.symm)
  rw [k.same,k.stack,se,de]

theorem SeedPublic.limb (h : SeedPublic s t) (acc : Bool) :
    limbEvents acc s = limbEvents acc t := by
  have front : decodedEvents (limbSetup acc) s = decodedEvents (limbSetup acc) t := by
    have pc := h.same
    have sp := h.stack
    cases s
    cases t
    simp only at pc sp
    subst_vars
    cases acc <;> rfl
  unfold limbEvents limbStart
  refine congrArg₂ List.append front ?_
  let p := s.pc - BitVec.ofNat 64 (oneSite acc)
  have pa : s.pc = p + BitVec.ofNat 64 (oneSite acc) := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta⟩ := prepare_limb s acc p pa
  obtain ⟨b,srcb,dstb⟩ := prepare_limb t acc p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans ((h.dest acc).trans dstb.symm)
  rw [k.same,k.stack,se,de]

theorem SeedPublic.clear (h : SeedPublic s t) (acc : Bool) :
    clearEvents acc s = clearEvents acc t := by
  have front : decodedEvents (clearSetup acc) s = decodedEvents (clearSetup acc) t := by
    have pc := h.same
    have sp := h.stack
    cases s
    cases t
    simp only at pc sp
    subst_vars
    cases acc <;> rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,dsta⟩ := prepare_clear s acc
  obtain ⟨b,dstb⟩ := prepare_clear t acc
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) (h.dest acc)).trans dstb.symm)
  rw [k.same,k.stack,de]

theorem SeedPublic.one (h : SeedPublic s t) (acc : Bool)
    (p : LimbProgress acc s) (q : LimbProgress acc t) :
    oneEvents acc s = oneEvents acc t := by
  obtain ⟨_,a⟩ := p
  obtain ⟨_,b⟩ := q
  exact congrArg₂ List.append (h.limb acc) ((h.after a b).clear acc)

theorem SeedPublic.row (h : SeedPublic s t) (p : RowProgress s) (q : RowProgress t) :
    rowEvents s = rowEvents t := by
  obtain ⟨⟨_,a⟩,x⟩ := p
  obtain ⟨⟨_,b⟩,y⟩ := q
  exact congrArg₂ List.append h.xy ((h.after a b).one false x y)

theorem row_length (s : Arm64.State) : (rowEvents s).length = 39 := by
  rfl

theorem init_length (s : Arm64.State) : (oneEvents true s).length = 43 := by
  rfl

#print axioms SeedPublic.dest
#print axioms SeedPublic.after
#print axioms SeedPublic.xy
#print axioms SeedPublic.limb
#print axioms SeedPublic.clear
#print axioms SeedPublic.one
#print axioms SeedPublic.row
#print axioms row_length
#print axioms init_length

end Crypto.BlsMillerLoop.ARM64
