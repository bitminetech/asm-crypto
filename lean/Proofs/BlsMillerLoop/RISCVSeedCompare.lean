import Proofs.BlsMillerLoop.RISCVSeedResult
import Proofs.BlsFp12CyclotomicPow.RISCVBoundaryPublic

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copy_public zeros_public)
attribute [local irreducible] loopObservations loop xyStage limbStage clearStage

structure SeedPublic (s t : Crypto.RISCV64.CPU) : Prop where
  same : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  output : s.reg 9 = t.reg 9
  cursor : s.reg 23 = t.reg 23

variable {s t : Crypto.RISCV64.CPU}

theorem SeedPublic.dest (h : SeedPublic s t) (acc : Bool) :
    seedDest acc s = seedDest acc t := by
  cases acc
  · exact congrArg (· + 480#64) h.cursor
  · exact h.output

theorem SeedPublic.after {u v : Crypto.RISCV64.CPU} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.s9.trans (h.output.trans q.kept.s9.symm),
    p.kept.s23.trans (h.cursor.trans q.kept.s23.symm)⟩

theorem copy_series (n : Nat) {u v : CPU} (k : SeedPublic u v)
    (a : u.reg 29 = v.reg 29) (b : u.reg 30 = v.reg 30) (c : u.reg 7 = v.reg 7) :
    loopObservations copyCycle n u = loopObservations copyCycle n v :=
  (copy_public n k.same a b c).1

theorem clear_series (n : Nat) {u v : CPU} (k : SeedPublic u v)
    (b : u.reg 30 = v.reg 30) (c : u.reg 7 = v.reg 7) :
    loopObservations zeroCycle n u = loopObservations zeroCycle n v :=
  (zeros_public n k.same b c).1

theorem SeedPublic.xy (h : SeedPublic s t) :
    xyEvents s = xyEvents t := by
  have front : observations (xySetup) s = observations (xySetup) t := by
    have pc := h.same

    cases s
    cases t
    simp only at pc
    subst_vars
    rfl
  unfold xyEvents xyStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,srca,dsta,cnta⟩ := prepare_xy s
  obtain ⟨b,srcb,dstb,cntb⟩ := prepare_xy t
  have k := h.after a b
  have se := srca.trans (h.cursor.trans srcb.symm)
  have de := dsta.trans ((congrArg (· + 288#64) h.cursor).trans dstb.symm)
  exact copy_series 24 k se de (cnta.trans cntb.symm)

theorem SeedPublic.limb (h : SeedPublic s t) (acc : Bool) :
    limbEvents acc s = limbEvents acc t := by
  have front : observations (limbSetup acc) s = observations (limbSetup acc) t := by
    cases acc <;>
      simp (config := {decide := true}) [limbSetup,one,locate,observations,Op.step,scalar,
        Crypto.Poly1305.RISCV64.scalar,Op.accesses,Crypto.Poly1305.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
        Instruction.step,CPU.advance,CPU.put,h.same]
  unfold limbEvents limbStart
  refine congrArg₂ List.append front ?_
  let p := s.pc - BitVec.ofNat 64 (oneSite acc)
  have pa : s.pc = p + BitVec.ofNat 64 (oneSite acc) := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta,cnta⟩ := prepare_limb s acc p pa
  obtain ⟨b,srcb,dstb,cntb⟩ := prepare_limb t acc p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans ((h.dest acc).trans dstb.symm)
  exact copy_series 6 k se de (cnta.trans cntb.symm)

theorem SeedPublic.clear (h : SeedPublic s t) (acc : Bool) :
    clearEvents acc s = clearEvents acc t := by
  have front : observations (clearSetup acc) s = observations (clearSetup acc) t := by
    have pc := h.same

    cases s
    cases t
    simp only at pc
    subst_vars
    cases acc <;> rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,dsta,cnta⟩ := prepare_clear s acc
  obtain ⟨b,dstb,cntb⟩ := prepare_clear t acc
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) (h.dest acc)).trans dstb.symm)
  exact clear_series (clearCount acc) k de (cnta.trans cntb.symm)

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

theorem row_length (s : Crypto.RISCV64.CPU) : (rowEvents s).length = 214 := by
  simp only [rowEvents,xyEvents,oneEvents,limbEvents,clearEvents,List.length_append,
    BlsFp12CyclotomicPow.RISCV64.observations_length,BlsFp12CyclotomicPow.RISCV64.loopObservations_length]
  rfl

theorem init_length (s : Crypto.RISCV64.CPU) : (oneEvents true s).length = 307 := by
  simp only [oneEvents,limbEvents,clearEvents,List.length_append,
    BlsFp12CyclotomicPow.RISCV64.observations_length,BlsFp12CyclotomicPow.RISCV64.loopObservations_length]
  rfl

#print axioms SeedPublic.dest
#print axioms SeedPublic.after
#print axioms copy_series
#print axioms clear_series
#print axioms SeedPublic.xy
#print axioms SeedPublic.limb
#print axioms SeedPublic.clear
#print axioms SeedPublic.one
#print axioms SeedPublic.row
#print axioms row_length
#print axioms init_length

end Crypto.BlsMillerLoop.RISCV64
