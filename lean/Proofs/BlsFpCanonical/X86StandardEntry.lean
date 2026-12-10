import Proofs.BlsFpCanonical.X86StandardCode
import Proofs.KzgFrCanonical.X86Entry
import Proofs.HMACSHA256.X86Setup

namespace Crypto.BlsFpCanonical.X86_64.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.HMACSHA256.X86_64 (lea_stack store_header_word)
open Crypto.Kzg.FrCanonical.X86_64 (observations)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (Event)

def literalMemory (m : Mem) (address : Val) : Mem :=
  let start := m.writeSize .q address 1
  let middle := ((start.writeSize .q (address + 8#64) 0).writeSize .q (address + 16#64) 0).writeSize .q (address + 24#64) 0
  (middle.writeSize .q (address + 32#64) 0).writeSize .q (address + 40#64) 0

structure LiteralReady (s t : Cpu) : Prop where
  mem : t.mem = literalMemory s.mem (s.regs.get .rsp)
  ptr : t.regs.get .rsi = s.regs.get .rsp
  stack : t.regs.get .rsp = s.regs.get .rsp
  src : t.regs.get .rdi = s.regs.get .rdi
  dst : t.regs.get .rdx = s.regs.get .rsi
  pc : t.rip = s.rip + 59#64
  live : t.ms = none

private theorem store_literal_effect (s : Cpu) (off value : Val) (width : Nat) (live : s.ms = none) :
    step (storeLiteral off value width) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp + off) value
        rip := s.rip + BitVec.ofNat 64 width } :=
  store_header_word s off value width live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2100000 in
theorem literal_effect (s : Cpu) (live : s.ms = none) : LiteralReady s (execute placeOne s) := by
  constructor <;>
    simp (config := {decide := true}) [placeOne, execute, store_literal_effect, addressOfLiteral, moveOutput, fromReg,
      Crypto.HMACSHA256.X86_64.move_reg, live, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, literalMemory]

def literalEvents (pc sp : Val) : List Event :=
  [(pc, storeLiteral 0 1 8, [⟨true, sp, 8⟩]),
   (pc + 8#64, storeLiteral 8 0 9, [⟨true, sp + 8#64, 8⟩]),
   (pc + 17#64, storeLiteral 16 0 9, [⟨true, sp + 16#64, 8⟩]),
   (pc + 26#64, storeLiteral 24 0 9, [⟨true, sp + 24#64, 8⟩]),
   (pc + 35#64, storeLiteral 32 0 9, [⟨true, sp + 32#64, 8⟩]),
   (pc + 44#64, storeLiteral 40 0 9, [⟨true, sp + 40#64, 8⟩]),
   (pc + 53#64, moveOutput, []),
   (pc + 56#64, addressOfLiteral, [])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem literal_events (s : Cpu) (live : s.ms = none) :
    observations placeOne s = literalEvents s.rip (s.regs.get .rsp) := by
  have store_access (u : Cpu) (off value : Val) (width : Nat) :
      localAccesses u (storeLiteral off value width) = some [⟨true, u.regs.get .rsp + off, 8⟩] := by
    simp [storeLiteral, fromReg, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  have address_access (u : Cpu) : localAccesses u addressOfLiteral = some [] := rfl
  have output_access (u : Cpu) : localAccesses u moveOutput = some [] := rfl
  simp (config := {decide := true}) only [placeOne, observations, literalEvents, store_access, address_access, output_access,
    store_literal_effect, live, BitVec.add_assoc, BitVec.add_zero, BitVec.reduceAdd, Option.getD_some]
  simp [moveOutput, Crypto.HMACSHA256.X86_64.move_reg, live, BitVec.add_assoc]

end Crypto.BlsFpCanonical.X86_64.StandardCall
