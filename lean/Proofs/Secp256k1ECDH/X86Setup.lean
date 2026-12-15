import Proofs.Secp256k1ECDH.X86RejectReplay
import Proofs.Secp256k1ECDH.X86Calls
import Proofs.Secp256k1PointAdd.X86Copy

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Secp256k1.PointAdd.X86_64 (CopyLayout copies Copied copy_prefix source destination)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 23000
set_option maxHeartbeats 2600000

def scalarRegister : Nat → GPR
  | 0 => .r8
  | 1 => .r9
  | 2 => .r10
  | _ => .r11

def storeScalar : List Instr :=
  (List.range 4).map fun i =>
    ⟨.mov .q (.mem (fromReg .rsp (BitVec.ofNat 64 (8 * i)))) (.reg (scalarRegister i)),
     if i = 0 then 4 else 5⟩

def setupMul := storeScalar
theorem setup_bytes : span 42 4 = setupMul := by decide +kernel

structure ScalarStored (s t : Cpu) : Prop where
  regs : t.regs = s.regs
  memory : byteView t.mem = writeLimbs (byteView s.mem) (s.regs.get .rsp) (limbs s)
  pc : t.rip = s.rip + 19#64
  live : t.ms = none

theorem storeWord_effect (s : Cpu) (r : GPR) (off : Val) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.mem (fromReg .rsp off)) (.reg r), n⟩ s =
      {s with mem := s.mem.writeSize .q (s.regs.get .rsp + off) (s.regs.get r), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q]

theorem scalar_stored (s : Cpu) (live : s.ms = none) : ScalarStored s (execute storeScalar s) := by
  let a := {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 0#64) (s.regs.get .r8), rip := s.rip + 4#64}
  let b := {a with mem := a.mem.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .r9), rip := a.rip + 5#64}
  let c := {b with mem := b.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .r10), rip := b.rip + 5#64}
  let d := {c with mem := c.mem.writeSize .q (s.regs.get .rsp + 24#64) (s.regs.get .r11), rip := c.rip + 5#64}
  have same : execute storeScalar s = d := by
    change step ⟨.mov .q (.mem (fromReg .rsp 24)) (.reg .r11), 5⟩
      (step ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩
      (step ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩
      (step ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩ s))) = _
    rw [show step ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .r8), 4⟩ s = a from storeWord_effect s .r8 0 4 live]
    rw [show step ⟨.mov .q (.mem (fromReg .rsp 8)) (.reg .r9), 5⟩ a = b from storeWord_effect a .r9 8 5 live]
    rw [show step ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r10), 5⟩ b = c from storeWord_effect b .r10 16 5 live]
    exact storeWord_effect c .r11 24 5 live
  rw [same]
  refine ⟨rfl, ?_, ?_, live⟩
  · simp (config := {decide := true}) [d, c, b, a, byteView_write64, BitVec.add_zero, writeLimbs, writeWords, wordAt, limbs]
  · simp only [d, c, b, a, BitVec.add_assoc]
    rfl

theorem accepted_pc {base : Val} {a : Crypto.Baseline.Authority} {s : Cpu} [Prefix s] (c : Entry base a s)
    (yes : valid (inputValue s) = true) : (tested s).rip = base + 143#64 := by
  have gate := native_gate c
  have entry := enter_native c
  rw [gate.pc, entry.key, yes, entry.pc, BitVec.add_assoc]
  rfl

end Crypto.Secp256k1.ECDH.X86_64
