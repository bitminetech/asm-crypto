import Proofs.Secp256k1Verify.X86Replay
import Proofs.Secp256k1ECDH.X86Rejected

namespace Crypto.Secp256k1.Verify.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)
open Crypto.HMACSHA256.X86_64 (savedOffset restoredState restored_stack_and_link restored_register
  restored_status restored_live frame_saved_word frame_saved_memory)

open Crypto.X86_64 (byteView_read)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_slice)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode)
open Crypto.Poly1305.X86_64 (callerStack callerEnter caller_enter_execution enteredCaller entered_caller_state execute_append)
open Crypto.P256.PointLoad.X86_64 (Readable Writable limbs moveArgument)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

set_option maxRecDepth 23000
set_option maxHeartbeats 2200000

def saveCode := callerEnter 840#64 7
def restoreCode := returnCode 840#64 7

theorem closing_bytes : span 214 8 = restoreCode := by decide +kernel

def frame (s : Cpu) : Region := stackRegion (s.regs.get .rsp) 888
def spills (s : Cpu) : Region := regionSlice (frame s) 840 48
def returnSlot (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩

structure Initial (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  stackRead : Readable authority (frame s)
  stackWrite : Writable authority (frame s)
  returnRead : Readable authority (returnSlot s)
  frameReturn : (frame s).Disjoint (returnSlot s)
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

def framed (s : Cpu) := execute saveCode s

theorem spills_base (s : Cpu) : (spills s).base = s.regs.get .rsp - 48#64 := by
  unfold spills frame
  rw [stackRegion_slice _ _ _ _ (by decide)]

structure Framed (s t : Cpu) : Prop where
  regs : t.regs = s.regs.set .rsp (s.regs.get .rsp - 888#64)
  memory : t.mem = pushedMemory s 6
  pc : t.rip = s.rip + 17#64
  live : t.ms = none

theorem framed_effect (s : Cpu) (live : s.ms = none) : Framed s (framed s) := by
  have same : framed s = enteredCaller s 840#64 7 := caller_enter_execution s _ _ live
  have opened := entered_caller_state s 840#64 7
  refine ⟨?_, (congrArg Cpu.mem same).trans opened.2.2.2,
    (congrArg Cpu.rip same).trans opened.2.1, (congrArg Cpu.ms same).trans (opened.1.trans live)⟩
  rw [same, opened.2.2.1, callerStack, BitVec.sub_sub]
  rfl

theorem framed_outside {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) (p : Val)
    (away : ¬(frame s).Contains p) : (framed s).mem.read p = s.mem.read p := by
  have room : 840 + 48 ≤ (frame s).bytes := by change 888 ≤ 888; decide
  have good := regionSlice_valid _ _ _ c.stackWrite.valid room
  have outside := caller_outside_delta (spills s) good p
    (fun inside => away (regionSlice_inside _ _ _ c.stackWrite.valid room p inside))
  rw [spills_base] at outside
  have offset : 48 ≤ (p - Crypto.HMACSHA256.X86_64.savedBase s).toNat := outside
  rw [(framed_effect s c.live).memory, ← Crypto.HMACSHA256.X86_64.frame_saved_memory .entry s]
  exact Crypto.HMACSHA256.X86_64.frame_saved_outside .entry s p offset

end Crypto.Secp256k1.Verify.X86_64
