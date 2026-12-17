import Proofs.KzgChallenge.X86Setup
import Proofs.KzgBlobToKzgCommitment.X86Control
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

open Crypto.Poly1305.X86_64 (step_add_operand)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000


open Crypto.Kzg.Challenge.X86_64 (lea_q store_reg_q)

def allocated (s : Cpu) :=
  let a := (s.regs.set .rdi (s.regs.get .r14 + 131072#64)).set .rsi (s.regs.get .rbx)
  let b := ((a.set .rdx (s.regs.get .r14)).set .rcx 4096#64).set .r8 (s.regs.get .r14 + 131216#64)
  {s with regs := b, rip := s.rip + 25#64}

theorem allocate_effect (s : Cpu) (live : s.ms = none) : execute allocate s = allocated s := by
  simp only [allocate,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ .rdi _ _ _ live,lea_q _ .rsi _ _ _ (by exact live),move_effect _ .rdx .r14 (by exact live),
    step_mov_reg_imm _ _ _ (by exact live),lea_q _ .r8 _ _ _ (by exact live)]
  simp (config := {decide := true}) [allocated,Regs.get_set_ne,BitVec.add_assoc,Value.writeView]
  all_goals rfl

def compressReady (s : Cpu) :=
  {s with regs := (s.regs.set .rdi (s.regs.get .r14 + 131072#64)).set .rsi (s.regs.get .r13), rip := s.rip + 11#64}

theorem prepare_compress_effect (s : Cpu) (live : s.ms = none) :
    execute prepareCompress s = compressReady s := by
  simp only [prepareCompress,execute,List.foldl_cons,List.foldl_nil]
  rw [lea_q _ .rdi _ _ _ live,lea_q _ .rsi _ _ _ (by exact live)]
  simp (config := {decide := true}) [compressReady,Regs.get_set_ne,BitVec.add_assoc]
  all_goals rfl
def multiply : Instr := ⟨.shift .shl .q (.reg .rcx) (.imm8 5),4⟩

theorem shifted (s : Cpu) (live : s.ms = none) :
    let t := step multiply s
    t.regs = s.regs.set .rcx (s.regs.get .rcx <<< 5) ∧ t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [multiply,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q]


def headerMem (s : Cpu) :=
  (s.mem.writeSize .q (s.regs.get .r14 + 131216#64) 4096#64).writeSize .q (s.regs.get .r14 + 131224#64) 168232#64


theorem header_generic (s : Cpu) (live : s.ms = none) (n : s.regs.get .rcx = 4096#64) :
    let t := execute headers s
    t.regs = s.regs.set .rcx 168232#64 ∧
    t.mem = (s.mem.writeSize .q (s.regs.get .r8) 4096#64).writeSize .q
      (s.regs.get .r8 + 8#64) 168232#64 ∧ t.rip = s.rip + 18#64 ∧ t.ms = none := by
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.get .r8) 4096#64, rip := s.rip + 3#64}
  have first : step ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩ s = u := by
    rw [store_reg_q s .r8 .rcx 0 3 live,n,show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  let v := step ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ (step multiply u)
  obtain ⟨regs,pc,mem,ok⟩ := shifted u live
  have mid : v.regs = s.regs.set .rcx 168232#64 ∧ v.mem = u.mem ∧
      v.rip = s.rip + 14#64 ∧ v.ms = none := by
    unfold v
    rw [step_add_operand _ _ _ _ ok rfl]
    simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
    simp (config := {decide := true}) [u,Regs.set_set_same,Regs.get_set_ne,
      Poly1305.addWord,n,live,BitVec.add_assoc]
    all_goals rfl
  have finish : execute headers s =
      step ⟨.mov .q (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩ v := by
    simp only [headers,execute,List.foldl_cons,List.foldl_nil,first]
    rfl
  dsimp only
  rw [finish,store_reg_q v .r8 .rcx 8 4 mid.2.2.2]
  simp only [mid.1,mid.2.1,mid.2.2.1,mid.2.2.2,Regs.get_set_same,Regs.get_set_ne _ _ _ _ (by decide : GPR.r8 ≠ .rcx),
    BitVec.add_assoc]
  all_goals simp [u,BitVec.add_assoc] <;> rfl

theorem header_effect (s : Cpu) (live : s.ms = none) :
    let t := execute headers (allocated s)
    t.regs = (allocated s).regs.set .rcx 168232#64 ∧ t.mem = headerMem s ∧
    t.rip = s.rip + 43#64 ∧ t.ms = none := by
  have count : (allocated s).regs.get .rcx = 4096#64 := by
    simp (config := {decide := true}) [allocated,Regs.get_set_ne]
  have q := header_generic (allocated s) (by simp only [allocated,live]) count
  refine ⟨q.1,q.2.1.trans ?_,q.2.2.1.trans ?_,q.2.2.2⟩
  all_goals simp [allocated,headerMem,BitVec.add_assoc]
  all_goals rfl

def readyRegs (s : Cpu) :=
  let a := ((allocated s).regs.set .rcx 168232#64).set .r9 (s.regs.get .r14 + 131072#64)
  let b := ((a.set .rdi (s.regs.get .rbx)).set .rsi (s.regs.get .r14)).set .rdx (s.regs.get .r14 + 131216#64)
  (b.set .rcx (s.regs.get .r14 + 131224#64)).set .r8 (s.regs.get .r14 + 131072#64)

theorem prepare_lincomb_effect (s : Cpu) (live : s.ms = none) :
    let t := execute prepareLincomb s
    t.regs = readyRegs s ∧ t.mem = headerMem s ∧ t.rip = s.rip + 62#64 ∧ t.ms = none := by
  rw [prepareLincomb,execute_append,execute_append,allocate_effect _ live]
  let u := execute headers (allocated s)
  obtain ⟨regs,mem,pc,ok⟩ := header_effect s live
  have moves : execute arguments u =
      {u with regs := readyRegs s,rip := u.rip + 19#64} := by
    simp only [arguments,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .r9 .rdi ok,move_effect _ .rdi .rsi (by exact ok),
      move_effect _ .rsi .rdx (by exact ok), move_effect _ .rdx .r8 (by exact ok),
      lea_q _ .rcx .r8 8 4 (by exact ok),move_effect _ .r8 .r9 (by exact ok)]
    simp only [u,regs]
    simp (config := {decide := true}) [readyRegs,allocated,Regs.get_set_ne,BitVec.add_assoc]
    all_goals rfl
  rw [moves]
  refine ⟨rfl,mem,?_,ok⟩
  change u.rip + 19#64 = _
  rw [show u.rip = _ from pc,BitVec.add_assoc]
  rfl

end Crypto.Kzg.BlobToKzgCommitment.X86_64
