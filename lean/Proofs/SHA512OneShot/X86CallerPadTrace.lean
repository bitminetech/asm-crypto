import Proofs.SHA512OneShot.X86FinalMarkerTrace
import Proofs.SHA512OneShot.X86ZeroPadTrace
import Proofs.SHA512OneShot.X86CallerExtraBlock

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 hiding zeroFinished zeroPrefix_effect
open Crypto.Reference.SHA512Digest (messageBlocks tailCount)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 8192 in
private theorem padZeroMemory {base s m extent auth} (call : CallerEntry base s m extent auth)
    (text : loaded finalImage (base + 400#64) (padMark (callerFinalizeSaved s m))) :
    ZeroPadMemory (base + 400#64) (logicalAuthority base s m extent) (padMark (callerFinalizeSaved s m))
      (m.bytes.size % 128 + 1) := by
  let saved := callerFinalizeSaved s m
  let marked := padMark saved
  let count := BitVec.ofNat 64 m.bytes.size
  have data := callerFinalizeSite call
  have ready := callerPadInput call
  have native := mark_effect saved count ready.live ready.countValue
  have addr : marked.rip = base + 400#64 + 40#64 := by
    rw [show marked.rip = _ from native.cursor, show saved.rip = _ from data.pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have mask : count &&& 127#64 = BitVec.ofNat 64 (m.bytes.size % 128) := by
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, show count.toNat = m.bytes.size from (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt call.memory.countFits),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide))]
  have index : marked.regs.get .rcx = BitVec.ofNat 64 (m.bytes.size % 128 + 1) := by
    rw [show marked.regs.get .rcx = _ from native.index, mask, BitVec.ofNat_add]
  have check : marked.rip + 19#64 = saved.rip + 45#64 := by
    rw [show marked.rip = _ from native.cursor, BitVec.add_assoc]
    rfl
  refine ⟨text, codeAuthority call finalImage 400 (by decide +kernel), addr,
    ⟨index, native.live, by rw [show marked.rip = _ from native.cursor]; exact ready.loop,
      by rw [check]; exact ready.exit⟩, ?_⟩
  intro j _ fit
  have buffer : marked.regs.get .r12 = s.regs.get .rsp - 192#64 := by
    rw [show marked.regs.get .r12 = _ from native.buffer, show saved.regs.get .rdi = _ from data.context]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [buffer]
  exact frameByte_write call 192 j (by decide) (by omega)

set_option maxRecDepth 8192 in
theorem callerPad_trace {base s t m n extentS extentT a b}
    (left : CallerEntry base s m extentS a) (right : CallerEntry base t n extentT b)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (size : m.bytes.size = n.bytes.size)
    (textS : loaded finalImage (base + 400#64) (callerFinalizeSaved s m))
    (textT : loaded finalImage (base + 400#64) (callerFinalizeSaved t n)) :
    ∃ es, LinkedReplay base (logicalAuthority base s m extentS) (callerFinalizeSaved s m) es (callerPadded s m) ∧
      LinkedReplay base (logicalAuthority base t n extentT) (callerFinalizeSaved t n) es (callerPadded t n) ∧
      es.length ≤ 2100 := by
  obtain ⟨_, p, q, markerCount⟩ := callerMarker_trace left right sp size textS textT
  let u := padMark (callerFinalizeSaved s m)
  let v := padMark (callerFinalizeSaved t n)
  let first := m.bytes.size % 128 + 1
  have a := padZeroMemory left (p.keepsText textS (codeAuthority left finalImage 400 (by decide +kernel)))
  have b : ZeroPadMemory (base + 400#64) (logicalAuthority base t n extentT) v first := by
    change ZeroPadMemory _ _ _ (m.bytes.size % 128 + 1)
    rw [size]
    exact padZeroMemory right (q.keepsText textT (codeAuthority right finalImage 400 (by decide +kernel)))
  have x := callerFinalizeSite left
  have y := callerFinalizeSite right
  have ua := callerPadInput left
  have vb := callerPadInput right
  have firstA := mark_effect (callerFinalizeSaved s m) _ ua.live ua.countValue
  have firstB := mark_effect (callerFinalizeSaved t n) _ vb.live vb.countValue
  have eqPtr := firstA.buffer.trans ((congrArg (fun p : Val => p + 72#64) (x.context.trans
    ((congrArg (fun p : Val => p - 264#64) sp).trans y.context.symm))).trans firstB.buffer.symm)
  obtain ⟨_, _, i, j, bound⟩ := zeroFinished_linkedReplayPublic_count (zeroPlacement_fromMemory a)
    (zeroPlacement_fromMemory b) a.input b.input (a.pc.trans b.pc.symm)
    (by have := Nat.mod_lt m.bytes.size (by decide : 0 < 128); omega) eqPtr
  have endT : zeroFinished v first = callerPadded t n := by
    change zeroFinished v (m.bytes.size % 128 + 1) = zeroFinished v (n.bytes.size % 128 + 1)
    rw [size]
  exact ⟨_, p.append (LinkedReplay.fromScalar (finalFetch base) i),
    q.append (endT ▸ LinkedReplay.fromScalar (finalFetch base) j), by rw [List.length_append]; omega⟩

end Crypto.SHA512OneShot.X86_64
