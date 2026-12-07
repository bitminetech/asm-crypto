import Proofs.P256PointLoad.Decode
import Proofs.KzgFrFromDigest.X86Entry
import Proofs.KzgFrFromBytes.X86Compare

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModAdd (Words subLimbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 4900000

def decodeWord (reg : GPR) (off : Nat) : List Instr :=
  [⟨.mov .q (.reg reg) (.mem (fromReg .rbp (BitVec.ofNat 64 off))), 4⟩, ⟨.bswap .q reg, 3⟩]

def loadCoordinate (off : Nat) : List Instr :=
  decodeWord .r11 off ++ decodeWord .r10 (off + 8) ++ decodeWord .r9 (off + 16) ++
    decodeWord .r8 (off + 24)

private def decodedSlice (i count : Nat) :=
  ((PointLoadImage.X86_64.instructions.drop i).take count).mapM decodeChunk

theorem coordinate_images : decodedSlice 13 8 = some (loadCoordinate 1) ∧
    decodedSlice 35 8 = some (loadCoordinate 33) := by decide +kernel

def limbs (s : Cpu) : Words :=
  ⟨s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11⟩

def loadedWord (s : Cpu) (reg : GPR) (off : Nat) : Cpu :=
  { s with
    regs := s.regs.set reg (Crypto.Kzg.FrFromDigest.decodeWord (byteView s.mem)
      (s.regs.get .rbp + BitVec.ofNat 64 off))
    rip := s.rip + 7#64 }

theorem wordEffect (s : Cpu) (reg : GPR) (off : Nat) (live : s.ms = none) :
    execute (decodeWord reg off) s = loadedWord s reg off := by
  simp only [decodeWord, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [loadedWord, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg,
    Value.writeView, Ea.addr, Ea.offset, fromReg, Regs.get_set_same, Regs.set_set_same,
    reverse_word, ← reverse_load_word, byteView_read64, BitVec.add_assoc]

structure CoordinateEffect (off : Nat) (s t : Cpu) : Prop where
  words : limbs t = digestWords (byteView s.mem) (s.regs.get .rbp + BitVec.ofNat 64 off)
  memory : t.mem = s.mem
  saved : ∀ r, r ≠ .r8 → r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r
  pc : t.rip = s.rip + 28#64
  live : t.ms = s.ms
  flags : t.flags = s.flags

theorem coordinate_effect (s : Cpu) (off : Nat) (live : s.ms = none) :
    CoordinateEffect off s (execute (loadCoordinate off) s) := by
  simp only [loadCoordinate, execute_append, wordEffect, loadedWord, live]
  constructor <;> simp (config := {decide := true}) [limbs, digestWords, Regs.get_set_same,
    Regs.get_set_ne, BitVec.ofNat_add, BitVec.add_assoc, live]
  intro r a b c d
  simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

end Crypto.P256.PointLoad.X86_64
