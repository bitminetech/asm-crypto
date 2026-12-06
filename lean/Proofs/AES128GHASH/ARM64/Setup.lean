import Proofs.AES128GHASH.ARM64.Boundary

namespace AES128GHASH.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)

theorem SerialInvocation.yGrants {base : BitVec 64} (call : SerialInvocation base) :
    readPair call.cpu (call.cpu.readReg64 .x0) := by
  exact ⟨by simpa using caller_region_read _ _ call.stateExtent call.stateRead 0 8 (by change 0 + 8 ≤ 16; decide),
    caller_region_read _ _ call.stateExtent call.stateRead 8 8 (by change 8 + 8 ≤ 16; decide)⟩

theorem SerialInvocation.hGrants {base : BitVec 64} (call : SerialInvocation base) :
    readPair call.cpu (call.cpu.readReg64 .x1) := by
  exact ⟨by simpa using caller_region_read _ _ call.keyExtent call.keyRead 0 8 (by change 0 + 8 ≤ 16; decide),
    caller_region_read _ _ call.keyExtent call.keyRead 8 8 (by change 8 + 8 ≤ 16; decide)⟩

theorem SerialInvocation.inputBlockGrants {base : BitVec 64} (call : SerialInvocation base) (n : Nat)
    (fit : 16 * (n + 1) ≤ (count call.cpu).toNat) :
    readPair call.cpu (call.cpu.readReg64 .x2 + BitVec.ofNat 64 (16 * n)) := by
  refine ⟨caller_region_read _ _ call.inputExtent call.inputRead (16 * n) 8 ?_, ?_⟩
  · change 16 * n + 8 ≤ (count call.cpu).toNat
    omega
  · have read := caller_region_read _ _ call.inputExtent call.inputRead (16 * n + 8) 8 (by
      change 16 * n + 8 + 8 ≤ (count call.cpu).toNat
      omega)
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using read

theorem SerialInvocation.load_replay {base : BitVec 64} (call : SerialInvocation base) :
    let out := runDecoded beginCode call.cpu
    ∃ obs, Replay (image base) call.cpu beginCode obs out ∧ out.pc = base + 0x20#64 ∧
      rolling out = limbsAt call.cpu.mem (yRegion call.cpu).base ∧
      key out = limbsAt call.cpu.mem (hRegion call.cpu).base ∧ HeaderFrame call.cpu out ∧
      out.sp = (scratchRegion call.cpu).base ∧ out.mem = call.cpu.mem ∧
      out.readReg64 .x2 = call.cpu.readReg64 .x2 ∧ count out = count call.cpu := by
  let s := call.cpu
  let out := runDecoded beginCode s
  obtain ⟨y, h, sp, mem, status, pc, args, ptr, count, _⟩ := begin_effect s call.yGrants call.hGrants
  have alive : out.status = .Running := status.trans call.live
  have here : s.pc = base + BitVec.ofNat 64 0 := by simpa using call.entry
  obtain ⟨seen, replay⟩ := fragment_replay outer_code_bound.1 here call.code alive
  refine ⟨seen, replay, ?_, y, h, args, sp, mem, ptr, count⟩
  exact pc.trans (congrArg (· + 32#64) call.entry)

#print axioms SerialInvocation.load_replay
end AES128GHASH.ARM64
