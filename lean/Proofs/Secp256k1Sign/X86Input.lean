import Proofs.Secp256k1Sign.X86Select
import Proofs.Secp256k1ECDH.X86Input

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Secp256k1.PublicKey (orderWords valid)
open Crypto.Kzg.FrFromDigest (decodeWord digestWords digestAt digestValue digest_words_value reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open ECDH.X86_64 (parentTrace trace_append observes)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

inductive Source where | key | hash | nonce

def Source.base : Source → GPR
  | .key => .r12
  | .hash => .rsi
  | .nonce => .rsp

def Source.off : Source → Val
  | .key | .hash => 0
  | .nonce => 88

def Source.width : Source → Nat
  | .key | .nonce => 5
  | .hash => 4

def Source.first : Source → Nat
  | .key => 4
  | .hash => 3
  | .nonce => 5

def Source.length (src : Source) := BitVec.ofNat 64 (src.first + 3 * src.width + 12)

def Source.address (src : Source) (s : Cpu) := s.regs.get src.base + src.off

def loadLimb (src : Source) (r : GPR) (off : Val) (size : Nat) : List Instr :=
  [loadWord r src.base (src.off + off) size, ⟨.bswap .q r, 3⟩]

def loadInput (src : Source) : List Instr :=
  ((loadLimb src .r11 0 src.first ++ loadLimb src .r10 8 src.width) ++
    loadLimb src .r9 16 src.width) ++ loadLimb src .r8 24 src.width

theorem key_bytes (os) : span os 10 8 = loadInput .key := by cases os <;> decide +kernel
theorem hash_bytes (os) : span os 38 8 = loadInput .hash := by cases os <;> decide +kernel
theorem draw_bytes (os) : span os 225 8 = loadInput .nonce := by cases os <;> decide +kernel
theorem key_check_bytes (os) : span os 10 24 = loadInput .key ++ gate := by cases os <;> decide +kernel
theorem nonce_input_bytes (os) : span os 225 31 = loadInput .nonce ++ nonce := by cases os <;> decide +kernel

def loaded (src : Source) (s : Cpu) (reg : GPR) (off : Val) (width : Nat) : Cpu :=
  {s with
    regs := s.regs.set reg (decodeWord (byteView s.mem) (src.address s + off))
    rip := s.rip + BitVec.ofNat 64 (width + 3)}

theorem load_limb (src : Source) (s : Cpu) (reg : GPR) (off : Val) (width : Nat) (live : s.ms = none) :
    execute (loadLimb src reg off width) s = loaded src s reg off width := by
  have load : X86.step (loadWord reg src.base (src.off + off) width) s = {s with
      regs := s.regs.set reg (s.mem.readSize .q (src.address s + off))
      rip := s.rip + BitVec.ofNat 64 width} := by
    rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
    simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg, Source.address,
      BitVec.add_assoc]
  simp only [loadLimb, execute, List.foldl_cons, List.foldl_nil, load]
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word,
    loaded, byteView_read64, ← reverse_load_word, BitVec.ofNat_add, BitVec.add_assoc]

structure InputRead (src : Source) (s t : Cpu) : Prop where
  words : limbs t = digestWords (byteView s.mem) (src.address s)
  memory : t.mem = s.mem
  pc : t.rip = s.rip + src.length
  saved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  live : t.ms = none

theorem read_input (src : Source) (s : Cpu) (live : s.ms = none) :
    InputRead src s (execute (loadInput src) s) := by
  let a := loaded src s .r11 0 src.first
  let b := loaded src a .r10 8 src.width
  let c := loaded src b .r9 16 src.width
  rw [loadInput, execute_append, execute_append, execute_append, load_limb src s _ _ _ live,
    load_limb src a _ _ _ (show a.ms = none from live), load_limb src b _ _ _ (show b.ms = none from live),
    load_limb src c _ _ _ (show c.ms = none from live)]
  refine ⟨?_, rfl, ?_, ?_, live⟩
  · cases src <;> simp (config := {decide := true}) [a, b, c, loaded, limbs, digestWords,
      Source.address, Source.base, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  · cases src <;> simp [a, b, c, loaded, Source.first, Source.width, Source.length, BitVec.add_assoc]
  · intro r i j k l
    simp only [loaded, a, b, c, Regs.get_set_ne _ _ _ _ i.symm, Regs.get_set_ne _ _ _ _ j.symm,
      Regs.get_set_ne _ _ _ _ k.symm, Regs.get_set_ne _ _ _ _ l.symm]

theorem InputRead.table {src : Source} {s t : Cpu} (h : InputRead src s t) :
    modulusWordsAt t = modulusWordsAt s := by
  simp (config := {decide := true}) [modulusWordsAt, h.memory, h.saved]

theorem input_operand (os) (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords) :
    (limbs (execute (span os 225 31) s)).value =
      (operand (digestValue (digestAt (byteView s.mem) (s.regs.get .rsp + 88#64)))).val := by
  have h := read_input .nonce s live
  rw [nonce_input_bytes, execute_append, (nonce_effect _ h.live (h.table.trans table)).words,
    safeWords_value, h.words, digest_words_value]
  rfl

theorem key_decision (os) (s : Cpu) (live : s.ms = none) (table : modulusWordsAt s = orderWords)
    (target : canonical (s.rip + 0x89d#64) = true) :
    let t := execute (span os 10 24) s
    t.rip = s.rip + (if valid (digestValue (digestAt (byteView s.mem) (s.regs.get .r12)))
      then 87#64 else 0x89d#64) ∧ t.regs.get .rax = 4#64 ∧ t.mem = s.mem ∧
      t.regs.get .rsp = s.regs.get .rsp := by
  have h := read_input .key s live
  have test := test_scalar _ h.live (h.table.trans table) (by rw [h.pc, BitVec.add_assoc]; exact target)
  simp only [key_check_bytes, execute_append]
  refine ⟨?_, test.status, test.memory.trans h.memory, (test.saved _ (by decide) (by decide)
    (by decide)).trans (h.saved _ (by decide) (by decide) (by decide) (by decide))⟩
  rw [test.pc, h.words, digest_words_value, h.pc]
  simp only [Source.address, Source.base, Source.off, show (0 : Val) = 0#64 from rfl, BitVec.add_zero]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem input_public (src : Source) {s t : Cpu} (pc : s.rip = t.rip)
    (addr : s.regs.get src.base = t.regs.get src.base) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (loadInput src) s = parentTrace (loadInput src) t := by
  cases src <;> simp only [Source.base] at addr
  all_goals
    simp (config := {decide := true}) [loadInput, loadLimb, Source.base, parentTrace, observes,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, fromReg, Ea.addr,
      Ea.offset, X86.step, Cpu.stopped, liveS, liveT, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, pc, addr]

theorem draw_public (os) {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (base : s.regs.get .r15 = t.regs.get .r15) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (span os 225 31) s = parentTrace (span os 225 31) t := by
  have a := read_input .nonce s liveS
  have b := read_input .nonce t liveT
  have next : (execute (loadInput .nonce) s).rip = (execute (loadInput .nonce) t).rip := by
    rw [a.pc, b.pc, pc]
  have table : (execute (loadInput .nonce) s).regs.get .r15 =
      (execute (loadInput .nonce) t).regs.get .r15 := by
    rw [a.saved _ (by decide) (by decide) (by decide) (by decide),
      b.saved _ (by decide) (by decide) (by decide) (by decide), base]
  rw [nonce_input_bytes, trace_append, trace_append, input_public .nonce pc sp liveS liveT,
    nonce_public next table a.live b.live]

end Crypto.Secp256k1.Sign.X86_64
