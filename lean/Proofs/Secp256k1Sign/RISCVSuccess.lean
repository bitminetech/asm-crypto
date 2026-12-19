import Proofs.Secp256k1Sign.Publication
import Proofs.Secp256k1Sign.RISCVReverseLoop

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Secp256k1.PublicKey (orderWords)

set_option maxRecDepth 23000
set_option maxHeartbeats 4100000

def okCode : List Op := [scalar (.addi 10 0 0) 2]
def success := (((rCode 4 ++ fetchWords 160 2) ++ normalize) ++ emit) ++ okCode

theorem success_bytes :
    span 745 3 = rSetup ∧ span 748 19 = rLoop ∧
    span 767 126 = ((fetchWords 160 2 ++ normalize) ++ emit) ++ okCode := by decide +kernel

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
def halfAt (s : CPU) := s.pc + 0x1c14#64

structure CanWrite (s : CPU) : Prop where
  reverse : Separate s
  table : wordsAt s (s.reg 25) = orderWords
  literal : wordsAt s (halfAt s) = halfOrder
  stack : Clear (slot s) (s.reg 19)
  pool : Clear (s.reg 25) (s.reg 19)
  half : Clear (halfAt s) (s.reg 19)
  bound : (wordsAt s (slot s)).value < order

structure Success (s t : CPU) : Prop where
  output : Published s.mem t.mem (s.reg 19) (savedR s) (wordsAt s (slot s))
  status : t.reg 10 = 0
  stack : t.reg 2 = s.reg 2
  pc : t.pc = s.pc + 568#64

def first (s : CPU) := runOps (rCode 4) s
def loadedS (s : CPU) := runOps (fetchWords 160 2) (first s)
def reduced (s : CPU) := runOps normalize (loadedS s)
def second (s : CPU) := runOps emit (reduced s)

structure Phases (s : CPU) : Prop where
  a : Reversed s (first s) 4
  b : Fetched (first s) (loadedS s) 160 2
  c : LowFrame (loadedS s) (reduced s) 220
  d : Written (reduced s) (second s)
  words : scalarWords (reduced s) = lowWords (wordsAt s (slot s))

attribute [local irreducible] runOps

theorem phases (s : CPU) (h : CanWrite s) : Phases s := by
  have a : Reversed s (first s) 4 := reverse_loop s h.reverse 4 (by decide)
  have b : Fetched (first s) (loadedS s) 160 2 := fetch_effect _ _ _
  have e : Emitted s.mem (first s).mem (s.reg 19) (savedR s) := reverse_output _ h.reverse
  have old (p : Addr) (clear : Clear p (s.reg 19)) : wordsAt (first s) p = wordsAt s p :=
    e.unchanged clear
  have read (p : Addr) : wordsAt (loadedS s) p = wordsAt (first s) p := by simp only [wordsAt,b.memory]
  have table : wordsAt (loadedS s) ((loadedS s).reg 25) = orderWords := by
    rw [read,b.table,a.pool,old _ h.pool,h.table]
  have addr : (loadedS s).pc + 0x1bba#64 = halfAt s := by
    rw [b.pc,a.pc]; simp [halfAt,BitVec.add_assoc]
  have half : wordsAt (loadedS s) ((loadedS s).pc + 0x1bba#64) = halfOrder := by
    rw [addr,read,old _ h.half,h.literal]
  have stored : wordsAt (loadedS s) ((loadedS s).reg 2 + 160#64) = scalarWords (loadedS s) := by
    rw [read,b.stack,b.words]; rfl
  have w : scalarWords (loadedS s) = wordsAt s (slot s) := by
    rw [b.words,a.sp]; exact old _ h.stack
  obtain ⟨y,c⟩ := low_effect _ table half stored (by rw [w]; exact h.bound)
  rw [w] at y
  exact ⟨a,b,c,emit_effect _,y⟩

theorem success_effect (s : CPU) (h : CanWrite s) : Success s (runOps success s) := by
  obtain ⟨a,b,c,d,w⟩ := phases s h
  have last := ok_effect (second s)
  rw [success,run_append,run_append,run_append,run_append]
  change Success s (runOps okCode (second s))
  refine ⟨⟨(first s).mem,reverse_output _ h.reverse,?_⟩,last.status,?_,?_⟩
  · rw [last.memory]
    have e : Emitted (reduced s).mem (second s).mem ((reduced s).reg 19 + 32#64)
        (scalarWords (reduced s)) := emit_output _
    rw [c.memory,b.memory,c.output,b.output,a.out,w] at e
    exact e
  · rw [last.saved _ (by decide),d.saved _ (by decide),c.stack,b.stack,a.sp]
  · rw [last.pc,d.pc,c.pc,b.pc,a.pc]
    simp [BitVec.add_assoc]

theorem success_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25) (out : s.reg 19 = t.reg 19)
    (hs : CanWrite s) (ht : CanWrite t) : observations success s = observations success t := by
  obtain ⟨a,b,c,d,_⟩ := phases s hs
  obtain ⟨i,j,k,l,_⟩ := phases t ht
  have ap : (first s).pc = (first t).pc := by rw [a.pc,i.pc,pc]
  have bp : (loadedS s).pc = (loadedS t).pc := by rw [b.pc,j.pc,ap]
  have cp : (reduced s).pc = (reduced t).pc := by rw [c.pc,k.pc,bp]
  have dp : (second s).pc = (second t).pc := by rw [d.pc,l.pc,cp]
  have r := reverse_loop_public pc sp out hs.reverse ht.reverse 4 (by decide)
  have x := fetch_public 160 2 ap (by rw [a.sp,i.sp,sp])
  have y := low_public bp (by rw [b.stack,j.stack,a.sp,i.sp,sp]) (by rw [b.table,j.table,a.pool,i.pool,pool])
  have z := emit_public cp (by rw [c.output,k.output,b.output,j.output,a.out,i.out,out])
  have last := ok_public dp
  simp only [second,reduced,loadedS,first] at x y z last
  simp only [success,observations_append,run_append,r,x,y,z,last]

end Crypto.Secp256k1.Sign.RISCV64
