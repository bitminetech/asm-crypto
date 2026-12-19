import Proofs.P256Sign.Publication
import Proofs.P256Sign.RISCVSerialize

namespace Crypto.P256.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.P256.PublicKey (orderWords)

set_option maxRecDepth 23000
set_option maxHeartbeats 4100000

def okCode : List Op := [scalar (.addi 10 0 0) 2]
def startOutput : List Op := [scalar (.add 20 0 19) 2,scalar (.addi 19 19 (-32#64)) 2]
def nextOutput : List Op := [scalar (.branch .eq 19 20 16) 4]
def resetOutput : List Op := [scalar (.add 19 0 20) 2]
def repeatOutput : List Op := [scalar (.jump (-270#64)) 2]
def prepareS := (resetOutput ++ fetchWords 160 2) ++ repeatOutput
def emitPart := emit ++ nextOutput
def success := (((startOutput ++ emitPart) ++ prepareS) ++ emitPart) ++ okCode

theorem success_bytes :
    span 760 2 = startOutput ∧ span 762 65 = emitPart ∧
    span 827 6 = prepareS ∧ span 833 1 = okCode := by decide +kernel

private theorem ok_effect (s : CPU) : Terminal s (runOps okCode s) 0 2 := by
  have eq : runOps okCode s = (s.advance 2).put 10 0 := rfl
  rw [eq]
  refine ⟨?_,rfl,rfl,?_⟩
  · simp [Crypto.RISCV64.reg_put]
  · intro r h
    rw [Crypto.RISCV64.reg_put]
    by_cases z : r = 0#5
    · subst r; simp; rfl
    · simp [z,h]

private theorem ok_public {s t : CPU} (pc : s.pc = t.pc) :
    observations okCode s = observations okCode t := by
  simp [okCode,observations,scalar,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

def slot (s : CPU) := s.reg 2 + 160#64

structure Success (s t : CPU) : Prop where
  output : Published s.mem t.mem (s.reg 19) (scalarWords s) (wordsAt s (slot s))
  status : t.reg 10 = 0
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 278#64

def beforeR (s : CPU) := runOps startOutput s
def afterR (s : CPU) := runOps emitPart (beforeR s)
def beforeS (s : CPU) := runOps prepareS (afterR s)
def afterS (s : CPU) := runOps emitPart (beforeS s)

structure Started (s t : CPU) : Prop where
  pc : t.pc = s.pc + 4#64
  sp : t.reg 2 = s.reg 2
  dst : t.reg 19 = s.reg 19 - 32#64
  limit : t.reg 20 = s.reg 19
  words : scalarWords t = scalarWords s
  mem : t.mem = s.mem

theorem start_effect (s : CPU) : Started s (beforeR s) := by
  constructor <;> simp (config := {decide := true}) [beforeR,startOutput,runOps,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,CPU.put,CPU.reg,scalarWords,BitVec.add_assoc,BitVec.sub_eq_add_neg]

structure Part (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 19 = s.reg 20 then 272#64 else 260#64
  sp : t.reg 2 = s.reg 2
  dst : t.reg 19 = s.reg 19
  limit : t.reg 20 = s.reg 20
  emitted : Emitted s.mem t.mem (s.reg 19 + 32#64) (scalarWords s)

private theorem next_effect (u : CPU) :
    runOps nextOutput u = { u with pc := u.pc + if u.reg 19 = u.reg 20 then 16#64 else 4#64 } := by
  simp only [nextOutput,runOps,List.foldl_cons,List.foldl_nil,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,CPU.advance,beq_iff_eq]
  by_cases h : u.reg 19#5 = u.reg 20#5 <;> simp [h]

private theorem jump_effect (s : CPU) :
    runOps repeatOutput s = { s with pc := s.pc + (-270#64) } := by
  simp only [repeatOutput,runOps,List.foldl_cons,List.foldl_nil,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step]

private theorem jump_reg (s : CPU) (i : Reg) : (runOps repeatOutput s).reg i = s.reg i := by
  simp only [jump_effect,CPU.reg]
private theorem jump_mem (s : CPU) : (runOps repeatOutput s).mem = s.mem := by
  rw [jump_effect]

private theorem written_part {s u : CPU} (e : Written s u)
    (h : Emitted s.mem u.mem (s.reg 19 + 32#64) (scalarWords s)) :
    Part s (runOps nextOutput u) := by
  rw [next_effect]
  refine ⟨?_,e.saved 2 (by decide),e.saved 19 (by decide),e.saved 20 (by decide),h⟩
  dsimp only
  rw [e.pc,e.saved 19 (by decide),e.saved 20 (by decide)]
  split <;> simp [BitVec.add_assoc]

theorem part_effect (s : CPU) : Part s (runOps emitPart s) := by
  rw [emitPart,run_append]
  exact written_part (emit_effect s) (emit_output s)

structure PreparedS (s t : CPU) : Prop where
  pc : t.pc = s.pc - 260#64
  sp : t.reg 2 = s.reg 2
  dst : t.reg 19 = s.reg 20
  limit : t.reg 20 = s.reg 20
  words : scalarWords t = wordsAt s (slot s)
  mem : t.mem = s.mem

theorem prepareS_effect (s : CPU) : PreparedS s (runOps prepareS s) := by
  let u := runOps resetOutput s
  let t := runOps (fetchWords 160 2) u
  have g : Fetched u t 160 2 := fetch_effect u 160 2
  have reset : u.reg 19 = s.reg 20 ∧ u.reg 20 = s.reg 20 ∧ u.reg 2 = s.reg 2 := by
    simp (config := {decide := true}) [u,resetOutput,runOps,scalar,Op.step,
      Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      CPU.advance,CPU.put,CPU.reg]
  rw [prepareS,run_append,run_append]
  change PreparedS s (runOps repeatOutput t)
  have jm (u : CPU) : (runOps resetOutput u).mem = u.mem := by rw [resetOutput,runOps]; rfl
  refine ⟨?_,(jump_reg _ _).trans (g.stack.trans reset.2.2),(jump_reg _ _).trans (g.output.trans reset.1),
    (jump_reg _ _).trans (g.selected.trans reset.2.1),?_,(jump_mem _).trans (g.memory.trans (jm s))⟩
  · rw [show (runOps repeatOutput t).pc = t.pc + (-270#64) by rw [jump_effect]]
    rw [g.pc,show u.pc = s.pc + 2#64 by unfold u; rw [resetOutput,runOps]; rfl]
    bv_omega
  · have same : scalarWords (runOps repeatOutput t) = scalarWords t := by
      simp only [scalarWords,jump_reg]
    rw [same,g.words,reset.2.2]
    unfold u
    simp only [wordsAt,jm,slot]
    rfl

attribute [local irreducible] runOps observations

structure OutputPhases (s : CPU) : Prop where
  r : Started s (beforeR s)
  first : Part (beforeR s) (afterR s)
  next : PreparedS (afterR s) (beforeS s)
  second : Part (beforeS s) (afterS s)
  firstPC : (afterR s).pc = s.pc + 264#64
  nextPC : (beforeS s).pc = s.pc + 4#64
  lastPC : (afterS s).pc = s.pc + 276#64

theorem phases (s : CPU) : OutputPhases s := by
  have a := start_effect s
  have b : Part (beforeR s) (afterR s) := part_effect _
  have c : PreparedS (afterR s) (beforeS s) := prepareS_effect _
  have d : Part (beforeS s) (afterS s) := part_effect _
  have p : (afterR s).pc = s.pc + 264#64 := by
    rw [b.pc,a.dst,a.limit,if_neg (by bv_omega),a.pc,BitVec.add_assoc]; rfl
  have q : (beforeS s).pc = s.pc + 4#64 := by rw [c.pc,p]; bv_omega
  refine ⟨a,b,c,d,p,q,?_⟩
  rw [d.pc,c.dst,c.limit,if_pos rfl,q,BitVec.add_assoc]; rfl

theorem success_effect (s : CPU) (h : Clear (slot s) (s.reg 19)) : Success s (runOps success s) := by
  obtain ⟨a,b,c,d,_,_,last⟩ := phases s
  have x := b.emitted
  rw [a.dst,BitVec.sub_add_cancel,a.mem,a.words] at x
  have y := d.emitted
  have z : wordsAt (afterR s) (slot (afterR s)) = wordsAt s (slot s) := by
    rw [slot,b.sp,a.sp]
    exact x.unchanged h
  rw [c.dst,b.limit,a.limit,c.mem,c.words,z] at y
  have g := ok_effect (afterS s)
  rw [success,run_append,run_append,run_append,run_append]
  change Success s (runOps okCode (afterS s))
  refine ⟨?_,g.status,?_,?_⟩
  · rw [g.memory]; exact ⟨_,x,y⟩
  · rw [g.saved _ (by decide),d.sp,c.sp,b.sp,a.sp]
  · rw [g.pc,last,BitVec.add_assoc]; rfl

theorem part_public {s t : CPU} (pc : s.pc = t.pc) (out : s.reg 19 = t.reg 19) :
    observations emitPart s = observations emitPart t := by
  have tail : observations nextOutput (runOps emit s) = observations nextOutput (runOps emit t) := by
    have eq : (runOps emit s).pc = (runOps emit t).pc := by rw [(emit_effect _).pc,(emit_effect _).pc,pc]
    simp [nextOutput,observations,scalar,Op.accesses,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,eq]
  simp only [emitPart,observations_append,emit_public pc out,tail]

theorem success_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (out : s.reg 19 = t.reg 19) : observations success s = observations success t := by
  have u := phases s
  have v := phases t
  have a : observations startOutput s = observations startOutput t := by
    simp [startOutput,observations,scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
      Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,pc]
  have b := part_public (s := beforeR s) (t := beforeR t) (by rw [u.r.pc,v.r.pc,pc])
    (by rw [u.r.dst,v.r.dst,out])
  have c : observations prepareS (afterR s) = observations prepareS (afterR t) := by
    have p : (afterR s).pc = (afterR t).pc := by rw [u.firstPC,v.firstPC,pc]
    have q : (afterR s).reg 2 = (afterR t).reg 2 := by rw [u.first.sp,v.first.sp,u.r.sp,v.r.sp,sp]
    have aux {x y : CPU} (p : x.pc = y.pc) (q : x.reg 2 = y.reg 2) :
        observations prepareS x = observations prepareS y := by
      change x.regs[2] = y.regs[2] at q
      simp (config := {decide := true}) [prepareS,resetOutput,fetchWords,repeatOutput,observations,
        scalar,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
        Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
        Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,p,q]
    exact aux p q
  have d := part_public (s := beforeS s) (t := beforeS t) (by rw [u.nextPC,v.nextPC,pc])
    (by rw [u.next.dst,v.next.dst,u.first.limit,v.first.limit,u.r.limit,v.r.limit,out])
  have f := ok_public (s := afterS s) (t := afterS t) (by rw [u.lastPC,v.lastPC,pc])
  simp only [afterS,beforeS,afterR,beforeR] at b c d f
  simp only [success,observations_append,run_append,a,b,c,d,f]

end Crypto.P256.Sign.RISCV64
