import Proofs.KzgCellChallenge.RISCVTranscriptPublic
import Proofs.KzgCellChallenge.RISCVNative
import Proofs.KzgChallenge.RISCVDigestPublic

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (Addr CPU Access publicRegs entryPublicRegs inputPayload reg_zero)
open Crypto.Poly1305.RISCV64 (Op Replay observations publicPath)
open Crypto.HMACSHA256.RISCV64 (sha_instruction_events_public returnCode return_events)

theorem common_digest {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) :
    (a.args.digest (a.cpu.reg 12#5)).base = (b.args.digest (b.cpu.reg 12#5)).base := by
  change a.cpu.reg 12#5 + BitVec.ofNat 64 (inputExtent a.args.commitments.size a.args.entries.size) =
    b.cpu.reg 12#5 + BitVec.ofNat 64 (inputExtent b.args.commitments.size b.args.entries.size)
  rw [same.work, same.commitments, same.entries]

private theorem sha_public {image : Image} {base : Addr} {a b : Invocation image base}
    (same : SamePublic a b) {s t sa sb oa ob : CPU} {head sha head' sha' : List (List Access)}
    (h : NativeHashLinked a s sa oa head sha) (h' : NativeHashLinked b t sb ob head' sha') :
    sha = sha' := by
  have input := h.abi.input.trans (same.work.trans h'.abi.input.symm)
  have output := h.abi.output.trans ((common_digest same).trans h'.abi.output.symm)
  have stack : sa.reg 2#5 = sb.reg 2#5 := by rw [h.abi.stack, h'.abi.stack, same.stack]
  have link := h.result.returned.symm.trans (h.returned.trans (h'.returned.symm.trans h'.result.returned))
  have eq : Crypto.RISCV64.SamePublicCall sa sb a.args.sha b.args.sha := by
    refine ⟨⟨h.entry.pc.trans h'.entry.pc.symm, ?_⟩, ?_, ?_⟩
    · intro r hr
      simp only [publicRegs, entryPublicRegs, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h₀ | h₁ | h₂ | ha | hb <;> subst r
      · exact (reg_zero sa).trans (reg_zero sb).symm
      · exact link
      · exact stack
      · exact input
      · exact output
    · change (message a.args.commitments a.args.entries).bytes.size =
        (message b.args.commitments b.args.entries).bytes.size
      rw [message_size, message_size, same.commitments, same.entries]
    · unfold inputPayload
      have aOffset : sa.mem.read64 (sa.reg 10 + 8) = 24#64 := h.entry.offsetValue
      have bOffset : sb.mem.read64 (sb.reg 10 + 8) = 24#64 := h'.entry.offsetValue
      rw [aOffset, bOffset]
      exact congrArg (· + 24#64) input
  rw [h.shaShape, h'.shaShape]
  exact sha_instruction_events_public _ _ _ _ _ _ _ h.entry h'.entry eq

private theorem edge_public {image : Image} (hash : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (callArgs hash ++ [callOp image hash]) s =
    observations (callArgs hash ++ [callOp image hash]) t := by
  have accepted : (publicPath (callArgs hash ++ [callOp image hash]) []).isSome = true := by
    cases hash <;> cases image <;> decide +kernel
  exact public_observations accepted pc (fun _ h => (List.not_mem_nil h).elim)

private theorem exit_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations returnOps s = observations returnOps t := by
  unfold returnOps
  rw [Crypto.Kzg.Challenge.RISCV64.occurrences_lift, Crypto.Kzg.Challenge.RISCV64.occurrences_lift,
    return_events, return_events, pc, sp]

theorem whole_public {image : Image} {base : Addr} {a b : FullInvocation image base}
    (same : SamePublic a.toInvocation b.toInvocation)
    {sa ia ha ea ma pa ta oa sb ib hb eb mb pb tb ob : CPU}
    {head shaEdge sha edge start product tail leave head' shaEdge' sha' edge' start' product' tail' leave' : List (List Access)}
    (pa₀ : Replay image.chunks base a.cpu (transcriptOps a.args.commitments.size a.args.entries.size) head sa)
    (pb₀ : Replay image.chunks base b.cpu (transcriptOps b.args.commitments.size b.args.entries.size) head' sb)
    (ra : TranscriptReady a.toInvocation sa) (rb : TranscriptReady b.toInvocation sb)
    (u : NativeHashLinked a.toInvocation sa ia ha shaEdge sha)
    (v : NativeHashLinked b.toInvocation sb ib hb shaEdge' sha')
    (d : NativeDigestLinked a ha ea ma pa ta edge start product tail)
    (d' : NativeDigestLinked b hb eb mb pb tb edge' start' product' tail')
    (f : Replay image.chunks base ta returnOps leave oa)
    (f' : Replay image.chunks base tb returnOps leave' ob) :
    (head ++ shaEdge) ++ sha ++ edge ++ start ++ product ++ tail ++ leave =
      (head' ++ shaEdge') ++ sha' ++ edge' ++ start' ++ product' ++ tail' ++ leave' := by
  have headEq := pa₀.observations_eq.trans ((transcript_observations same).trans pb₀.observations_eq.symm)
  have hashEdgeEq := u.wrapper.observations_eq.trans
    ((edge_public true (ra.pc.trans rb.pc.symm)).trans v.wrapper.observations_eq.symm)
  have frEdgeEq := d.edgePath.observations_eq.trans
    ((edge_public false (u.returned.trans v.returned.symm)).trans d'.edgePath.observations_eq.symm)
  obtain ⟨ca, prA, da⟩ := d.child
  obtain ⟨cb, prB, db⟩ := d'.child
  have data : Crypto.Kzg.FrFromDigest.RISCV64.SamePublic ca cb := by
    rw [Crypto.Kzg.FrFromDigest.RISCV64.SamePublic, prA, prB]
    change ea.reg 2#5 = eb.reg 2#5 ∧ ea.reg 11#5 = eb.reg 11#5 ∧ ea.reg 10#5 = eb.reg 10#5 ∧ ea.reg 1#5 = eb.reg 1#5
    have linkA : ea.reg 1#5 = base + 546#64 := by
      rw [← replay_out d.edgePath, Crypto.Poly1305.RISCV64.execute_append]
      have path := call_entry (image := image) (base := base) false ha
      rw [show Crypto.Poly1305.RISCV64.execute [callOp image false]
          (Crypto.Poly1305.RISCV64.execute (callArgs false) ha) =
          called image base false (Crypto.Poly1305.RISCV64.execute (callArgs false) ha) by
        exact call_effect _ _ false _ (by rw [(call_arguments ha false).1, u.returned, BitVec.add_assoc]; rfl)]
      exact path.2.1
    have linkB : eb.reg 1#5 = base + 546#64 := by
      rw [← replay_out d'.edgePath, Crypto.Poly1305.RISCV64.execute_append]
      have path := call_entry (image := image) (base := base) false hb
      rw [show Crypto.Poly1305.RISCV64.execute [callOp image false]
          (Crypto.Poly1305.RISCV64.execute (callArgs false) hb) =
          called image base false (Crypto.Poly1305.RISCV64.execute (callArgs false) hb) by
        exact call_effect _ _ false _ (by rw [(call_arguments hb false).1, v.returned, BitVec.add_assoc]; rfl)]
      exact path.2.1
    exact ⟨by rw [d.abi.stack, d'.abi.stack, same.stack],
      d.abi.input.trans ((common_digest same).trans d'.abi.input.symm),
      d.abi.output.trans (same.result.trans d'.abi.output.symm), linkA.trans linkB.symm⟩
  have digest := Crypto.Kzg.FrFromDigest.RISCV64.paired_path_trace data da.original db.original
  have sp : ta.reg 2#5 = tb.reg 2#5 := by rw [d.sp, d'.sp, same.stack]
  have ret := f.observations_eq.trans ((exit_public (d.pc.trans d'.pc.symm) sp).trans f'.observations_eq.symm)
  rw [headEq, hashEdgeEq, sha_public same u v, frEdgeEq, ret]
  simpa only [List.append_assoc] using congrArg (fun z => (head' ++ shaEdge') ++ sha' ++ edge' ++ z ++ leave') digest

end Crypto.Kzg.CellChallenge.RISCV64
