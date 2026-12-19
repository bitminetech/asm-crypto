import Proofs.BlsMillerLoop.X86SeedResult

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

structure SeedPublic (s t : X86.Cpu) : Prop where
  same : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  output : s.regs.get .rbx = t.regs.get .rbx
  cursor : s.regs.get .r15 = t.regs.get .r15
  left : s.ms = none
  right : t.ms = none

variable {s t : X86.Cpu}

theorem SeedPublic.dest (h : SeedPublic s t) (acc : Bool) :
    seedDest acc s = seedDest acc t := by
  cases acc
  · exact congrArg (· + 480#64) h.cursor
  · exact h.output

theorem SeedPublic.after {u v : X86.Cpu} {n : Word} {m m' : Arm64.Memory} (h : SeedPublic s t)
    (p : SeedBlock s u n m) (q : SeedBlock t v n m') : SeedPublic u v :=
  ⟨p.pc.trans ((congrArg (· + n) h.same).trans q.pc.symm),
    p.stack.trans (h.stack.trans q.stack.symm),
    p.kept.rbx.trans (h.output.trans q.kept.rbx.symm),
    p.kept.r15.trans (h.cursor.trans q.kept.r15.symm),p.live,q.live⟩

theorem SeedPublic.xy (h : SeedPublic s t) :
    xyEvents s = xyEvents t := by
  have front : observations (xySetup) s = observations (xySetup) t := by
    have pc := h.same
    have ls := h.left; have lt := h.right
    cases s
    cases t
    simp only at pc ls lt
    subst_vars
    rfl
  unfold xyEvents xyStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,srca,dsta⟩ := prepare_xy s h.left
  obtain ⟨b,srcb,dstb⟩ := prepare_xy t h.right
  have k := h.after a b
  have se := srca.trans (h.cursor.trans srcb.symm)
  have de := dsta.trans ((congrArg (· + 288#64) h.cursor).trans dstb.symm)
  exact xy_public 24 k.same se de k.left k.right

theorem SeedPublic.limb (h : SeedPublic s t) (acc : Bool) :
    limbEvents acc s = limbEvents acc t := by
  have front : observations (limbSetup acc) s = observations (limbSetup acc) t := by
    have pc := h.same
    have ls := h.left; have lt := h.right
    cases s
    cases t
    simp only at pc ls lt
    subst_vars
    cases acc <;> rfl
  unfold limbEvents limbStart
  refine congrArg₂ List.append front ?_
  let p := s.rip - BitVec.ofNat 64 (oneSite acc)
  have pa : s.rip = p + BitVec.ofNat 64 (oneSite acc) := by unfold p; rw [BitVec.sub_add_cancel]
  have pb := h.same.symm.trans pa
  obtain ⟨a,srca,dsta⟩ := prepare_limb s h.left acc p pa
  obtain ⟨b,srcb,dstb⟩ := prepare_limb t h.right acc p pb
  have k := h.after a b
  have se := srca.trans (srcb.symm)
  have de := dsta.trans ((h.dest acc).trans dstb.symm)
  exact (one_words_public (List.range 6) k.same se de k.output k.left k.right).1

theorem SeedPublic.clear (h : SeedPublic s t) (acc : Bool) :
    clearEvents acc s = clearEvents acc t := by
  have front : observations (clearSetup acc) s = observations (clearSetup acc) t := by
    have pc := h.same
    have ls := h.left; have lt := h.right
    cases s
    cases t
    simp only at pc ls lt
    subst_vars
    cases acc <;> rfl
  unfold clearEvents clearStart
  refine congrArg₂ List.append front ?_
  obtain ⟨a,dsta,zeroa⟩ := prepare_clear s h.left acc
  obtain ⟨b,dstb,zerob⟩ := prepare_clear t h.right acc
  have k := h.after a b
  have de := dsta.trans ((congrArg (· + 48#64) (h.dest acc)).trans dstb.symm)
  exact zeros_public (clearCount acc) k.same de k.left k.right zeroa zerob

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

theorem row_length (s : X86.Cpu) : (rowEvents s).length = 126 := by
  rfl

theorem init_length (s : X86.Cpu) : (oneEvents true s).length = 148 := by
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

end Crypto.BlsMillerLoop.X86_64
