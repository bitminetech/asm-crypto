import Proofs.KzgChallenge.RISCVPublicLocal
import Proofs.KzgChallenge.RISCVDigestPublic
import Proofs.KzgChallenge.RISCVSchedule

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.RISCV64 (Addr CPU Access publicRegs entryPublicRegs inputPayload reg_zero)
open Crypto.Poly1305.RISCV64 (Op observations)
open Crypto.HMACSHA256.RISCV64 (sha_instruction_events_public)

abbrev SamePublic {image : Image} {base : Addr} (a b : FullInvocation image base) := SameRegisters a.cpu b.cpu

attribute [local irreducible] copyHistory copies

private theorem workspace_public {image : Image} {base : Addr} {a b : FullInvocation image base}
    (p : SamePublic a b) {s t : CPU} {u v : List Op} {l r : List (List Access)}
    (left : WorkspacePath a.toInvocation s u l) (right : WorkspacePath b.toInvocation t v r) : l = r := by
  obtain ⟨head, before, h, first, next, copied, pc, trace⟩ := left.shape
  obtain ⟨head', before', h', first', next', copied', pc', trace'⟩ := right.shape
  have aRegs := blob_regs base a.cpu
  have bRegs := blob_regs base b.cpu
  have blobPC : (blobStart base a.cpu).pc = (blobStart base b.cpu).pc := by rw [blob_pc, blob_pc, a.pc, b.pc]
  have blob := copy_public 16384 16384 (by decide) (by decide) (by decide) first first' blobPC
    (by rw [aRegs.1, bRegs.1, p.blob]) (by rw [aRegs.2.1, bRegs.2.1, scratchData, scratchData, p.scratch])
    aRegs.2.2.1 bRegs.2.2.1
  have midPC := pc.trans pc'.symm
  have commitPC : (readyCommitment before).pc = (readyCommitment before').pc := congrArg (· + 6#64) midPC
  have aCommit := commitment_cursor copied
  have bCommit := commitment_cursor copied'
  have commit := copy_public 6 6 (by decide) (by decide) (by decide) next next' commitPC
    (by rw [aCommit.1, bCommit.1, p.commitment]) (by rw [aCommit.2.1, bCommit.2.1, scratchData, scratchData, p.scratch])
    aCommit.2.2 bCommit.2.2
  rw [trace, trace', h, h', entry_public (a := a.toInvocation) (b := b.toInvocation) p, blob, straight_arguments_public image (.inl rfl) midPC, commit]

private theorem sha_public {image : Image} {base : Addr} {a b : FullInvocation image base}
    (p : SamePublic a b) {w w' sa sb oa ob : CPU} {ops ops' : List Op} {head sha head' sha' : List (List Access)}
    (h : HashPath a.toInvocation w ops head sha sa oa) (h' : HashPath b.toInvocation w' ops' head' sha' sb ob) :
    sha = sha' := by
  have input : sa.reg 10#5 = sb.reg 10#5 := by rw [h.abi.input, h'.abi.input, scratchData, scratchData, p.scratch]
  have output : sa.reg 11#5 = sb.reg 11#5 := by rw [h.abi.output, h'.abi.output, scratchData, scratchData, p.scratch]
  have stack : sa.reg 2#5 = sb.reg 2#5 := by rw [h.abi.stack, h'.abi.stack, p.sp]
  have eq : Crypto.RISCV64.SamePublicCall sa sb (message a.blob a.commitment) (message b.blob b.commitment) := by
    refine ⟨⟨h.shaEntry.pc.trans h'.shaEntry.pc.symm, ?_⟩, by rw [message_size, message_size], ?_⟩
    · intro r hr
      simp only [publicRegs, entryPublicRegs, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
        List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h₀ | h₁ | h₂ | ha | hb <;> subst r
      · exact (reg_zero sa).trans (reg_zero sb).symm
      · exact h.link.trans h'.link.symm
      · exact stack
      · exact input
      · exact output
    · unfold inputPayload
      have aOffset : sa.mem.read64 (sa.reg 10 + 8) = 24#64 := h.shaEntry.offsetValue
      have bOffset : sb.mem.read64 (sb.reg 10 + 8) = 24#64 := h'.shaEntry.offsetValue
      rw [aOffset, bOffset]
      exact congrArg (· + 24#64) input
  rw [h.shaShape, h'.shaShape]
  exact sha_instruction_events_public _ _ _ _ _ _ _ h.shaEntry h'.shaEntry eq

theorem same_observations {image : Image} {base : Addr} {a b : FullInvocation image base}
    (p : SamePublic a b)
    {w sa ha ea ma pa ta oa w' sb hb eb mb pb tb ob : CPU}
    {ops edgeOps ops' edgeOps' : List Op}
    {head sha edge early body late tail head' sha' edge' early' body' late' tail' : List (List Access)}
    (h : HashPath a.toInvocation w ops head sha sa ha) (h' : HashPath b.toInvocation w' ops' head' sha' sb hb)
    {ca cb : Digest.ChildInvocation (digestBase image base)}
    (d : DigestPath a h ca edgeOps edge early body late ea ma pa ta)
    (d' : DigestPath b h' cb edgeOps' edge' early' body' late' eb mb pb tb)
    (f : Finish a ta oa tail) (f' : Finish b tb ob tail') :
    head ++ sha ++ edge ++ early ++ body ++ late ++ tail =
      head' ++ sha' ++ edge' ++ early' ++ body' ++ late' ++ tail' := by
  obtain ⟨_, _, wa, aHead⟩ := h.shape
  obtain ⟨_, _, wb, bHead⟩ := h'.shape
  have first : head = head' := by
    rw [aHead, bHead, workspace_public p wa wb, straight_arguments_public image (.inr (.inl rfl)) (wa.pc.trans wb.pc.symm)]
  have call : edge = edge' := by
    rw [d.shape, d'.shape, straight_arguments_public image (.inr (.inr rfl)) (h.returned.trans h'.returned.symm)]
  have childPublic : Crypto.Kzg.FrFromDigest.RISCV64.SamePublic ca cb := by
    rw [Crypto.Kzg.FrFromDigest.RISCV64.SamePublic, d.projected, d'.projected]
    change ea.reg 2#5 = eb.reg 2#5 ∧ ea.reg 10#5 = eb.reg 10#5 ∧ ea.reg 11#5 = eb.reg 11#5 ∧ ea.reg 1#5 = eb.reg 1#5
    exact ⟨by rw [d.abi.stack, d'.abi.stack, p.sp], by rw [d.abi.input, d'.abi.input, scratchData, scratchData, p.scratch],
      by rw [d.abi.output, d'.abi.output, p.output], d.link.trans d'.link.symm⟩
  have digest := Crypto.Kzg.FrFromDigest.RISCV64.paired_path_trace childPublic d.digest.original d'.digest.original
  have sp : ta.reg 2#5 = tb.reg 2#5 := by rw [d.stack, d'.stack, p.sp]
  have returned : tail = tail' := f.path.observations_eq.trans
    ((exit_public image (d.returned.trans d'.returned.symm) sp).trans f'.path.observations_eq.symm)
  rw [first, sha_public p h h', call, returned]
  simpa only [List.append_assoc] using congrArg (fun events => head' ++ sha' ++ edge' ++ events ++ tail') digest

end Crypto.Kzg.Challenge.RISCV64
