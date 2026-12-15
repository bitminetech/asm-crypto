import Proofs.Secp256k1ECDH.X86Accepted
import Proofs.Secp256k1ECDH.X86Prefix

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 23000
set_option maxHeartbeats 4000000

theorem load_limb_public {s t : Cpu} (reg : GPR) (offset : Val) (width : Nat)
    (pc : s.rip = t.rip) (input : s.regs.get .rbx = t.regs.get .rbx)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (loadLimb reg offset width) s = parentTrace (loadLimb reg offset width) t := by
  simp [loadLimb, parentTrace, observes, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Crypto.Poly1305.X86_64.loadWord,
    Crypto.ChaCha20.X86_64.fromReg, Ea.addr, Ea.offset, step_mov_reg_mem,
    liveS, liveT, Cpu.setReg, Cpu.getReg, Value.writeView, Cpu.setRip, pc, input]
  rw [step_mov_reg_mem _ _ _ liveS rfl, step_mov_reg_mem _ _ _ liveT rfl]
  simp [Cpu.setRip, pc]

theorem load_key_public {s t : Cpu} (pc : s.rip = t.rip)
    (input : s.regs.get .rbx = t.regs.get .rbx) (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace loadKey s = parentTrace loadKey t := by
  simp only [loadKey, trace_append, Crypto.Poly1305.X86_64.execute_append]
  have h1 := load_limb_public .r11 0 3 pc input liveS liveT
  have hs1 := load_limb s .r11 0 3 liveS
  have ht1 := load_limb t .r11 0 3 liveT
  rw [h1, hs1, ht1]
  have pc1 : (loadedLimb s .r11 0 3).rip = (loadedLimb t .r11 0 3).rip := by simp [loadedLimb, pc]
  have in1 : (loadedLimb s .r11 0 3).regs.get .rbx = (loadedLimb t .r11 0 3).regs.get .rbx := by simp [loadedLimb, Regs.get_set_ne, input]
  have h2 := load_limb_public .r10 8 4 pc1 in1 liveS liveT
  have hs2 := load_limb (loadedLimb s .r11 0 3) .r10 8 4 liveS
  have ht2 := load_limb (loadedLimb t .r11 0 3) .r10 8 4 liveT
  rw [h2, hs2, ht2]
  have pc2 : (loadedLimb (loadedLimb s .r11 0 3) .r10 8 4).rip = (loadedLimb (loadedLimb t .r11 0 3) .r10 8 4).rip := by simp [loadedLimb, pc]
  have in2 : (loadedLimb (loadedLimb s .r11 0 3) .r10 8 4).regs.get .rbx = (loadedLimb (loadedLimb t .r11 0 3) .r10 8 4).regs.get .rbx := by simp [loadedLimb, Regs.get_set_ne, input]
  have h3 := load_limb_public .r9 16 4 pc2 in2 liveS liveT
  have hs3 := load_limb (loadedLimb (loadedLimb s .r11 0 3) .r10 8 4) .r9 16 4 liveS
  have ht3 := load_limb (loadedLimb (loadedLimb t .r11 0 3) .r10 8 4) .r9 16 4 liveT
  rw [h3, hs3, ht3]
  have h4 : parentTrace (loadLimb .r8 24 4) (loadedLimb (loadedLimb (loadedLimb s .r11 0 3) .r10 8 4) .r9 16 4) =
      parentTrace (loadLimb .r8 24 4) (loadedLimb (loadedLimb (loadedLimb t .r11 0 3) .r10 8 4) .r9 16 4) := by
    apply load_limb_public .r8 24 4 <;> simp [loadedLimb, Regs.get_set_ne, pc, input, liveS, liveT]
  rw [h4]

end Crypto.Secp256k1.ECDH.X86_64
