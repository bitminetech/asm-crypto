import Proofs.BlsMillerAdd.X86Zero
import Proofs.BlsMillerAdd.One

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMillerAdd.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg relative)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsG2Add.X86_64 (leaQ copyWord copied copy_facts)
open Crypto.BlsMiller (Layout)
open Crypto.BlsFp12Conjugate (copyWords prefix_subset)

def oneAddressing (adx : Bool) (pc : Nat) (off : Val) : List Instr :=
  [leaQ .rcx (relative (BitVec.ofInt 64 (oneOffset adx - pc - 7))) 7,leaQ .rdx (fromReg .r14 off) 7]

def preparedOne (adx : Bool) (pc : Nat) (off : Val) (s : Cpu) := execute (oneAddressing adx pc off) s

theorem copy_prefix (adx : Bool) (pc : Nat) (off : Val) (s : Cpu) (live : s.ms = none) :
    preparedOne adx pc off s =
      {s with
        regs := (s.regs.set .rcx (s.rip+7#64+BitVec.ofInt 64 (oneOffset adx - pc - 7))).set .rdx (s.regs.get .r14+off),
        rip := s.rip+14#64} := by
  let disp := BitVec.ofInt 64 (oneOffset adx - pc - 7)
  let t := step (leaQ .rcx (relative disp) 7) s
  have first : t = {s with regs := s.regs.set .rcx (s.rip+7#64+disp),rip := s.rip+7#64} := by
    simp [t,leaQ,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setReg,Cpu.setRip,Value.writeView_q,
      relative,Ea.offset,BitVec.add_assoc]
  change step (leaQ .rdx (fromReg .r14 off) 7) t = _
  rw [show step (leaQ .rdx (fromReg .r14 off) 7) t = _ from lea_reg _ _ _ _ _ (by rw [first]; exact live),first]
  simp [Regs.get_set_ne,BitVec.add_assoc,disp]


def constant (adx : Bool) (base : Val) := base + BitVec.ofInt 64 (oneOffset adx)

def realCode (adx : Bool) :=
  oneAddressing adx 326 192#64 ++ ((List.range 6).map copyWord).flatten

def afterOne (adx : Bool) (s : Cpu) := execute (fillZ adx) s

variable {s : Cpu} {base : Val} {l : Layout}

theorem real_effect (adx : Bool) (p : Pointers l s) (pc : s.rip = base + 326#64)
    (live : s.ms = none) (pool : Pool (byteView s.mem) (l.work + 192#64) (constant adx base)) :
    let u := execute (realCode adx) s
    byteView u.mem = copyWords (byteView s.mem) (l.work + 192#64) (constant adx base) 6 ∧
    Pointers l u ∧ u.rip = base + 386#64 ∧ u.ms = none := by
  letI : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  let t := preparedOne adx 326 192#64 s
  have init := copy_prefix adx 326 192#64 s live
  have dst : t.regs.get .rdx = l.work + 192#64 := by
    rw [show t = _ from init,Regs.get_set_same,p.work]
  have src : t.regs.get .rcx = constant adx base := by
    rw [show t = _ from init,Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .rcx by decide),Regs.get_set_same,pc]
    cases adx <;> simp [constant,oneOffset,Image.x86OneDelta,Image.x86ADXOneDelta,BitVec.add_assoc]
  have mem : t.mem = s.mem := by rw [show t = _ from init]
  have next : t.rip = s.rip + 14#64 := by rw [show t = _ from init]
  have running : t.ms = none := by rw [show t = _ from init]; exact live
  have facts := copy_facts t running (by rw [src]; exact pool.source)
    (by rw [dst]; exact (split_z pool.dest).1)
    (by
      rw [dst,src]
      exact fun a h => pool.separated a ⟨prefix_subset (count := 12) (n := 6) (by decide) h.1,h.2⟩)
    6 (by decide)
  have shape : execute (realCode adx) s = copied 6 t := by
    rw [realCode,execute_append]
    rfl
  have kept (r : GPR) (a : r ≠ .rax) (b : r ≠ .rdx) (c : r ≠ .rcx) :
      (copied 6 t).regs.get r = s.regs.get r := by
    rw [facts.kept r a,show t = _ from init,Regs.get_set_ne _ _ _ _ (Ne.symm b),
      Regs.get_set_ne _ _ _ _ (Ne.symm c)]
  dsimp only
  rw [shape]
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,facts.live⟩
  · rw [facts.memory,mem,dst,src]
    simp only [byteView_read64]
    rfl
  · exact (kept .rbp (by decide) (by decide) (by decide)).trans p.point
  · exact (kept .r12 (by decide) (by decide) (by decide)).trans p.affine
  · exact (kept .r13 (by decide) (by decide) (by decide)).trans p.scalar
  · exact (kept .rbx (by decide) (by decide) (by decide)).trans p.line
  · exact (kept .r14 (by decide) (by decide) (by decide)).trans p.work
  · exact (kept .rsp (by decide) (by decide) (by decide)).trans p.sp
  · rw [facts.pc,next,pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl

theorem one_effect (adx : Bool) (p : Pointers l s) (pc : s.rip = base + 326#64)
    (live : s.ms = none) (pool : Pool (byteView s.mem) (l.work + 192#64) (constant adx base)) :
    let t := afterOne adx s
    SetOne (l.work + 192#64) (byteView s.mem) (byteView t.mem) ∧
    Pointers l t ∧ t.rip = base + 437#64 ∧ t.ms = none := by
  obtain ⟨mem,regs,atEnd,running⟩ := real_effect adx p pc live pool
  letI : Crypto.BlsG2Double.X86_64.FeatureProfile := ⟨adx⟩
  have h := fill_zero _ 240#64 7 6 running
  have split : fillZ adx = realCode adx ++ zeroWords 240#64 7 6 := by cases adx <;> rfl
  dsimp only
  rw [afterOne, split, execute_append]
  refine ⟨?_,⟨?_,?_,?_,?_,?_,?_⟩,?_,h.live⟩
  · rw [h.memory,mem,regs.work,
      show l.work + 240#64 = l.work + 192#64 + 48#64 by bv_omega]
    exact pool.complete
  · exact (h.held .rbp (by decide) (by decide) (by decide)).trans regs.point
  · exact (h.held .r12 (by decide) (by decide) (by decide)).trans regs.affine
  · exact (h.held .r13 (by decide) (by decide) (by decide)).trans regs.scalar
  · exact (h.held .rbx (by decide) (by decide) (by decide)).trans regs.line
  · exact (h.held .r14 (by decide) (by decide) (by decide)).trans regs.work
  · exact (h.held .rsp (by decide) (by decide) (by decide)).trans regs.sp
  · rw [h.pc,atEnd,BitVec.add_assoc]
    rfl

#print axioms copy_prefix
#print axioms real_effect
#print axioms one_effect

end Crypto.BlsMillerAdd.X86_64
