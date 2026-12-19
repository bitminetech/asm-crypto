import Proofs.Secp256k1Verify.X86KeyGate
import Proofs.Secp256k1Sign.X86Input

namespace Crypto.Secp256k1.Verify.X86_64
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

inductive Source where | firstHalf | digest | secondHalf

def Source.base : Source → GPR
  | .firstHalf => .r14
  | .digest => .r13
  | .secondHalf => .r14

def Source.off : Source → Val
  | .firstHalf | .digest => 0
  | .secondHalf => 32

def Source.width : Source → Nat
  | .firstHalf | .digest | .secondHalf => 4

def Source.first : Source → Nat
  | .firstHalf => 3
  | .digest | .secondHalf => 4

def Source.length (src : Source) := BitVec.ofNat 64 (src.first + 3 * src.width + 12)

def Source.address (src : Source) (s : Cpu) := s.regs.get src.base + src.off

def loadLimb (src : Source) (r : GPR) (off : Val) (size : Nat) : List Instr :=
  [loadWord r src.base (src.off + off) size, ⟨.bswap .q r, 3⟩]

def loadInput (src : Source) : List Instr :=
  ((loadLimb src .r11 0 src.first ++ loadLimb src .r10 8 src.width) ++
    loadLimb src .r9 16 src.width) ++ loadLimb src .r8 24 src.width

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
    simp [Value.writeView, Ea.addr, Ea.offset, fromReg, Source.address,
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

theorem input_public (src : Source) {s t : Cpu} (pc : s.rip = t.rip)
    (addr : s.regs.get src.base = t.regs.get src.base) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (loadInput src) s = parentTrace (loadInput src) t := by
  cases src <;> simp only [Source.base] at addr
  all_goals
    simp (config := {decide := true}) [loadInput, loadLimb, Source.base, parentTrace, observes,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, fromReg, Ea.addr,
      Ea.offset, X86.step, Cpu.stopped, liveS, liveT,
      Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, pc, addr]

end Crypto.Secp256k1.Verify.X86_64
