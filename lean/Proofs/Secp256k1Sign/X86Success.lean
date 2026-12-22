import Proofs.Secp256k1Sign.Publication
import Proofs.Secp256k1Sign.X86Serialize

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey (orderWords)
open Crypto.X86_64 (byteView byteView_read64)
open ECDH.X86_64 (parentTrace trace_append observes)

set_option maxRecDepth 21000
set_option maxHeartbeats 3700000

def okCode : List Instr := [⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩]
def success := (((emit false ++ fetchWords 160) ++ normalize) ++ emit true) ++ okCode

theorem success_bytes (os) : span os 385 48 = success := by cases os <;> decide +kernel

private theorem ok_effect (s : Cpu) (live : s.ms = none) : Terminal s (runOps okCode s) 0 2 := by
  simp only [okCode,runOps,List.foldl_cons,List.foldl_nil]
  constructor
  all_goals simp (config := {decide := true}) [X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Regs.get_set_same,Value.writeView]
  intro r h
  exact Regs.get_set_ne _ _ _ _ (Ne.symm h)

private theorem ok_public {s t : Cpu} (pc : s.rip = t.rip) :
    parentTrace okCode s = parentTrace okCode t := by
  simp [okCode,parentTrace,observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,pc]

def slot (s : Cpu) := s.regs.get .rsp + 160#64

structure CanWrite (s : Cpu) : Prop where
  live : s.ms = none
  table : modulusWordsAt s = orderWords
  stack : Clear (slot s) (s.regs.get .r14)
  pool : Clear (s.regs.get .r15) (s.regs.get .r14)

structure Success (s t : Cpu) : Prop where
  output : Published (byteView s.mem) (byteView t.mem) (s.regs.get .r14) (limbs s) (readLimbs s.mem (slot s))
  status : t.regs.get .rax = 0
  stack : t.regs.get .rsp = s.regs.get .rsp
  pc : t.rip = s.rip + 177#64
  live : t.ms = none

def first (s : Cpu) := runOps (emit false) s
def loadedS (s : Cpu) := runOps (fetchWords 160) (first s)
def reduced (s : Cpu) := runOps normalize (loadedS s)
def second (s : Cpu) := runOps (emit true) (reduced s)

structure Phases (s : Cpu) : Prop where
  a : Written false s (first s)
  b : Fetched (first s) (loadedS s) 160
  c : Low (loadedS s) (reduced s)
  d : Written true (reduced s) (second s)
  words : limbs (loadedS s) = readLimbs s.mem (slot s)

attribute [local irreducible] runOps

private theorem pool_view (s : Cpu) :
    modulusWordsAt s = Crypto.P256.ModAdd.ARM64.readLimbs (byteView s.mem) (s.regs.get .r15) := by
  simp only [modulusWordsAt,Crypto.P256.ModAdd.ARM64.readLimbs,byteView_read64]

theorem phases (s : Cpu) (h : CanWrite s) : Phases s := by
  have a : Written false s (first s) := emit_effect false s h.live
  have b : Fetched (first s) (loadedS s) 160 := fetch_effect _ _ a.live
  have e : Emitted (byteView s.mem) (byteView (first s).mem) (s.regs.get .r14) (limbs s) :=
    emit_output false s h.live
  have table : modulusWordsAt (loadedS s) = orderWords := by
    rw [← h.table,pool_view,pool_view,b.memory,b.saved _ (by decide) (by decide) (by decide) (by decide),
      a.saved _ (by decide),e.unchanged h.pool]
  have c : Low (loadedS s) (reduced s) := low_effect _ b.live table
  refine ⟨a,b,c,emit_effect true _ c.live,?_⟩
  rw [b.words,a.saved _ (by decide)]
  exact e.unchanged h.stack

theorem success_effect (s : Cpu) (h : CanWrite s) : Success s (runOps success s) := by
  obtain ⟨a,b,c,d,w⟩ := phases s h
  have last := ok_effect (second s) d.live
  have keep (r : GPR) (which : r = .rsp ∨ r = .r14) :
      (reduced s).regs.get r = s.regs.get r := by
    rcases which with rfl | rfl <;> simp (config := {decide := true}) [c.regs,b.saved,a.saved]
  rw [success,execute_append,execute_append,execute_append,execute_append]
  change Success s (runOps okCode (second s))
  refine ⟨⟨byteView (first s).mem,emit_output false _ h.live,?_⟩,last.status,?_,?_,last.live⟩
  · rw [last.memory]
    have e : Emitted (byteView (reduced s).mem) (byteView (second s).mem)
        ((reduced s).regs.get .r14 + 32#64) (limbs (reduced s)) := emit_output true _ c.live
    rw [c.memory,b.memory,keep _ (Or.inr rfl),c.words,w] at e
    exact e
  · rw [last.saved _ (by decide),d.saved _ (by decide),keep _ (Or.inl rfl)]
  · rw [last.pc,d.pc,c.pc,b.pc,a.pc]
    simp [BitVec.add_assoc]

theorem success_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (pool : s.regs.get .r15 = t.regs.get .r15) (out : s.regs.get .r14 = t.regs.get .r14)
    (hs : CanWrite s) (ht : CanWrite t) : parentTrace success s = parentTrace success t := by
  obtain ⟨a,b,c,d,_⟩ := phases s hs
  obtain ⟨i,j,k,l,_⟩ := phases t ht
  have ap : (first s).rip = (first t).rip := by rw [a.pc,i.pc,pc]
  have bp : (loadedS s).rip = (loadedS t).rip := by rw [b.pc,j.pc,ap]
  have cp : (reduced s).rip = (reduced t).rip := by rw [c.pc,k.pc,bp]
  have dp : (second s).rip = (second t).rip := by rw [d.pc,l.pc,cp]
  have x := fetch_public 160 ap (by simp (config := {decide := true}) [a.saved,i.saved,sp]) a.live i.live
  have y := low_public bp (by simp (config := {decide := true}) [b.saved,j.saved,a.saved,i.saved,pool]) b.live j.live
  have z := emit_public true cp (by simp (config := {decide := true})
    [c.regs,k.regs,b.saved,j.saved,a.saved,i.saved,out]) c.live k.live
  simp only [success,trace_append,execute_append,emit_public false pc out hs.live ht.live]
  simp only [second,reduced,loadedS,first] at x y z dp
  rw [x,y,z,ok_public dp]

end Crypto.Secp256k1.Sign.X86_64
