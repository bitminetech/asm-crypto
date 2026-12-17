import Proofs.BlsG2Uncompress.ARMStoreOne

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses caller_region_write
  caller_outside_delta runDecoded addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords writeWords_canWrite writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (addImm)

def outputCoordinate (origin : State) (offset : Nat) : Region := regionSlice (output origin) offset 48

def zeroEnd (site : ZeroSite) := zeroStart site + 4 + 4 * site.pairs

structure StoredZero (base : Address) (origin before out : State) (site : ZeroSite) (area : Region) : Prop where
  cursor : Cursor base origin out (zeroEnd site)
  memory : out.mem = writeWords before.mem area.base (fun _ => 0#64) site.words
  frame : ∀ p, ¬area.Contains p → out.mem.cells p = before.mem.cells p

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

private theorem zero_registers (site : ZeroSite) :
    (zeroCode site).all (Crypto.AES128CTR.ARM64.preservesRegisters keepPointers) = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 2500000 in
theorem zero_traced {base : Address} (c : Invocation base) {s : State} (site : ZeroSite)
    (cur : Cursor base c.cpu s (zeroStart site)) (ctx : Context base c.cpu s) (area : Region)
    (location : site.dest (s.readReg64 .x20) s.sp = area.base)
    (length : 8 * site.words = area.bytes) (valid : area.Valid)
    (writable : ∀ p, area.Contains p → s.mem.canWrite p 1 = true) :
    ∃ out, LinkedExecution (imageAt base) s (zeroEvents s.pc s.sp area.base site.pairs) out ∧
      StoredZero base c.cpu s out site area := by
  have writes (i : Fin site.words) : s.mem.canWrite
      (site.dest (s.readReg64 .x20) s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [location]
    exact caller_region_write _ _ valid writable _ _ (by rw [← length]; have bound := i.isLt; omega)
  obtain ⟨mem, pc, sp, live, obs⟩ := zero_output site s writes
  rw [location] at mem obs
  obtain ⟨events, replay, run⟩ := wrapper_segment (zero_checked site) cur.pc (ctx.loaded .wrapper)
    (live.trans cur.live)
  rw [Crypto.BlsG2Neg.ARM64.replay_observes replay, obs] at run
  have kept := decoded_register_frame keepPointers (zeroCode site) s (zero_registers site)
  refine ⟨_, run, ⟨⟨?_, sp.trans cur.stack, (kept.regs 19 (by decide)).trans cur.inputPointer,
    (kept.regs 20 (by decide)).trans cur.outputPointer,
    (kept.regs 21 (by decide)).trans cur.header, live.trans cur.live⟩, mem, ?_⟩⟩
  · rw [pc, cur.pc, BitVec.add_assoc, BitVec.add_assoc]
    cases site <;> rfl
  · intro p away
    rw [mem]
    apply writeWords_outside
    rw [length]
    exact caller_outside_delta _ valid p away

#print axioms zero_traced

end Crypto.BlsG2Uncompress.ARM64
