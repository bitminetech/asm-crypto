import Proofs.Secp256k1PublicKey.Code
import Proofs.BlsSecretKey.X86Input
import Proofs.P256PointLoad.X86Coordinates

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromDigest (decodeWord digestWords digestAt digestValue digest_words_value reverse_load_word)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)

set_option maxRecDepth 15000
set_option maxHeartbeats 4000000

def loadLimb (r : GPR) (offset : Val) (width : Nat) : List Instr :=
  [loadWord r .rbx offset width, ⟨.bswap .q r, 3⟩]

def loadKey : List Instr :=
  ((loadLimb .r11 0 3 ++ loadLimb .r10 8 4) ++ loadLimb .r9 16 4) ++ loadLimb .r8 24 4

theorem key_load_bytes : span 9 8 = loadKey := by decide +kernel

def loadedLimb (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) : Cpu :=
  {s with
    regs := s.regs.set reg (decodeWord (byteView s.mem) (s.regs.get .rbx + offset))
    rip := s.rip + BitVec.ofNat 64 (width + 3)}

theorem load_limb (s : Cpu) (reg : GPR) (offset : Val) (width : Nat) (live : s.ms = none) :
    execute (loadLimb reg offset width) s = loadedLimb s reg offset width := by
  have load : step (loadWord reg .rbx offset width) s = {s with
      regs := s.regs.set reg (s.mem.readSize .q (s.regs.get .rbx + offset))
      rip := s.rip + BitVec.ofNat 64 width} := by
    rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
    simp [Cpu.setReg, Cpu.getReg, Value.writeView, Ea.addr, Ea.offset, fromReg]
  simp only [loadLimb, execute, List.foldl_cons, List.foldl_nil, load]
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word,
    loadedLimb, byteView_read64, ← reverse_load_word, BitVec.ofNat_add, BitVec.add_assoc]

structure LoadedKey (s t : Cpu) : Prop where
  words : limbs t = digestWords (byteView s.mem) (s.regs.get .rbx)
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 27#64
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem loaded_limbs (s : Cpu) (live : s.ms = none) : LoadedKey s (execute loadKey s) := by
  let h := loadedLimb s .r11 0 3
  let u := loadedLimb h .r10 8 4
  let l := loadedLimb u .r9 16 4
  have hLive : h.ms = none := live
  have uLive : u.ms = none := live
  have lLive : l.ms = none := live
  rw [loadKey, execute_append, execute_append, execute_append,
    load_limb s .r11 0 3 live, load_limb h .r10 8 4 hLive,
    load_limb u .r9 16 4 uLive, load_limb l .r8 24 4 lLive]
  constructor <;> simp (config := {decide := true}) [h, u, l, loadedLimb, limbs, digestWords,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, BitVec.add_zero, live]
  all_goals try rfl

theorem loaded_key_value (s : Cpu) (live : s.ms = none) :
    (limbs (execute loadKey s)).value = digestValue (digestAt (byteView s.mem) (s.regs.get .rbx)) := by
  rw [(loaded_limbs s live).words, digest_words_value]

end Crypto.Secp256k1.PublicKey.X86_64
