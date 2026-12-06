import Proofs.SHA512OneShot.RISCV64UpdateReference

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute callerLeave caller_return_memory caller_enter_execution savedBase)
open Crypto.SHA512Block.RISCV64 (seedUpdateEntered seedUpdateBeforeBlocks seedFinalizeStatus
  seedFinalizeStatus_effect contextCount contextBuffer outsideFrame)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (write64_cells_outside)

structure OutsideUpdate (s : CPU) (message : ByteList) (p : Addr) : Prop where
  saved : 104 ≤ (p - savedBase s).toNat
  compressor : messageBlocks message.bytes.data ≠ [] →
    outsideFrame (fullCall (seedUpdateBeforeBlocks (seedUpdateEntered s))) p
  hash : 64 ≤ (p - (seedUpdateEntered s).reg 10#5).toNat
  count : 8 ≤ (p - contextCount (seedUpdateEntered s)).toNat
  buffer : message.bytes.size % 128 ≤ (p - contextBuffer (seedUpdateEntered s)).toNat

attribute [local irreducible] messageBlocks

set_option maxRecDepth 8192 in
theorem messageUpdate_outside (s : CPU) (message : ByteList) (input : UpdateReferenceInput s message)
    (p : Addr) (apart : OutsideUpdate s message p) :
    (messageUpdate s message).mem.cells p = s.mem.cells p := by
  let entry := seedUpdateEntered s
  let data := seedUpdateBeforeBlocks entry
  let blocks := messageBlocks message.bytes.data
  let tail := message.bytes.size % 128
  let body := updateBody s blocks.length tail
  let out := messageUpdate s message
  let bytes := BitVec.ofNat 64 message.bytes.size
  have init := emptyUpdate_effect entry bytes input.abi.empty input.descriptor.count
  have blockCount : data.reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length := by
    rw [show data.reg 18#5 = bytes from init.bytes]
    exact fullBlocks message input.lengthFit
  have tailCount : (data.reg 18#5).toNat % 128 = tail := by
    rw [show data.reg 18#5 = bytes from init.bytes, show bytes.toNat = _ from
      BitVec.toNat_ofNat _ _ |>.trans (Nat.mod_eq_of_lt input.lengthFit)]
  have core := updateData_effect data blocks blockCount input.abi.ready input.abi.copyApart
  rw [tailCount] at core
  have returnedMemory : out.mem = body.mem :=
    (caller_return_memory 0 (execute seedFinalizeStatus body)).trans (seedFinalizeStatus_effect body).2.2.1
  have ctx : data.reg 8#5 = entry.reg 10#5 := init.context
  have buffer : data.reg 8#5 + 72#64 = contextBuffer entry := congrArg (· + 72#64) ctx
  have kept : body.mem.cells p = data.mem.cells p := core.frame p
    (fun nonzero => apart.compressor fun empty => nonzero (by simp [blocks, empty]))
    (by rw [ctx]; exact apart.hash) (by rw [buffer]; exact apart.buffer)
  have changed : data.mem = entry.mem.write64 (contextCount entry) bytes := init.memory
  have saved : entry.mem.cells p = s.mem.cells p := by
    change (seedUpdateEntered s).mem.cells p = s.mem.cells p
    rw [seedUpdateEntered, (caller_enter_execution s 0).2.2]
    exact writeWords_outside _ _ _ 13 p apart.saved
  change out.mem.cells p = s.mem.cells p
  rw [returnedMemory, kept, changed, write64_cells_outside _ _ _ _ apart.count, saved]

end Crypto.SHA512OneShot.RISCV64
