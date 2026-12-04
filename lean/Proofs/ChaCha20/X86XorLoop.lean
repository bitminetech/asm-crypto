import Proofs.ChaCha20.X86XorControl

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (address_reconstruct)

def runCopy (w : CopyWidth) : Nat → Cpu → Cpu
  | 0, s => s
  | n + 1, s => runCopy w n (execute w.control (execute w.copy s))

structure CopyEntry (w : CopyWidth) (n : Nat) (s : Cpu) : Prop where
  live : s.stopped = false
  pc : canonical s.rip = true
  limit : (w.limit s).toNat = (copyIndex s).toNat + w.bytes * n
  sourceSeparate : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (source s) i ≠ atByte (target s) j
  scratchSeparate : ∀ i < w.bytes * n, ∀ j < w.bytes * n, atByte (scratch s) i ≠ atByte (target s) j

structure CopyResult (w : CopyWidth) (n : Nat) (s out : Cpu) : Prop where
  writes : XorWrites (source s) (scratch s) (target s) (w.bytes * n) (byteView s.mem) (byteView out.mem)
  live : out.stopped = false
  index : (copyIndex out).toNat = (w.limit s).toNat
  pc : out.rip = s.rip + (if n = 0 then 0#64 else 13#64 + w.after)
  keeps : ∀ r, r ≠ .rcx → r ≠ .rax → out.regs.get r = s.regs.get r

private theorem distance_of_disjoint (p base : Val) (n : Nat) (apart : ∀ j < n, p ≠ atByte base j) :
    n ≤ (p - base).toNat := by
  by_contra! near
  exact apart _ near (address_reconstruct base p).symm

attribute [local irreducible] execute

set_option maxHeartbeats 6000000 in
theorem copy_loop (w : CopyWidth) (n : Nat) (s : Cpu) (entry : CopyEntry w n s) :
    CopyResult w n s (runCopy w n s) := by
  induction n generalizing s with
  | zero =>
    refine ⟨by simp [XorWrites, runCopy], entry.live, ?_, ?_, fun _ _ _ => rfl⟩
    · first | exact entry.limit.symm | simpa using entry.limit.symm
    · simp [runCopy]
  | succ n ih =>
    let copied := execute w.copy s
    let next := execute w.control copied
    obtain ⟨writes, code, live, preserve⟩ := copy_step w s entry.live
    change byteView copied.mem = _ at writes
    change copied.rip = _ at code
    have onLoop : copied.rip - 13#64 = s.rip := by rw [code, BitVec.add_sub_cancel]
    have control : CopyControl w copied next := copy_control w copied live (by rw [onLoop]; exact entry.pc)
    have keeps (r : GPR) (other : r ≠ .rcx) (no : r ≠ .rax) : next.regs.get r = s.regs.get r :=
      (control.preserved r other).trans (preserve r no)
    have index : copyIndex next = copyIndex s + BitVec.ofNat 64 w.bytes := by
      rw [control.index]
      exact congrArg (· + BitVec.ofNat 64 w.bytes) (preserve .rcx (by decide))
    have indexNat : (copyIndex next).toNat = (copyIndex s).toNat + w.bytes := by
      have fits := (w.limit s).isLt
      have whole := entry.limit
      rw [Nat.mul_succ] at whole
      rw [index, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : w.bytes < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
    have limitCopied : w.limit copied = w.limit s := by
      cases w
      · rfl
      · exact preserve .r15 (by decide)
    have limitNext : w.limit next = w.limit s := by
      cases w
      · rfl
      · exact keeps .r15 (by decide) (by decide)
    have geometry : source next = atByte (source s) w.bytes ∧ target next = atByte (target s) w.bytes ∧
        scratch next = atByte (scratch s) w.bytes := by
      have regIndex : next.regs.get .rcx = s.regs.get .rcx + BitVec.ofNat 64 w.bytes := index
      simp only [source, target, scratch, atByte, regIndex,
        keeps .r13 (by decide) (by decide), keeps .r14 (by decide) (by decide),
        keeps .rsp (by decide) (by decide), BitVec.add_assoc, true_and]
    obtain ⟨src, dst, ks⟩ := geometry
    have terminates : (copyIndex next).toNat < (w.limit copied).toNat ↔ n ≠ 0 := by
      have width : 0 < w.bytes := by cases w <;> decide
      rw [indexNat, limitCopied, entry.limit, Nat.mul_succ]
      constructor
      · intro h e
        subst n
        simp at h
      · intro positive
        have product : 0 < w.bytes * n := Nat.mul_pos width (Nat.pos_of_ne_zero positive)
        omega
    have first : XorWrites (source s) (scratch s) (target s) w.bytes (byteView s.mem) (byteView next.mem) := by
      rw [control.mem, writes]
      cases w
      · exact singleWordWrites _ _ _ _
      · exact singleByteWrites _ _ _ _
    have tailEntry (positive : n ≠ 0) : CopyEntry w n next := by
      refine ⟨control.live, ?_, ?_, ?_, ?_⟩
      · rw [control.pc, if_pos (terminates.mpr positive), onLoop]
        exact entry.pc
      · rw [limitNext, indexNat, entry.limit, Nat.mul_succ, Nat.add_assoc,
          Nat.add_comm w.bytes (w.bytes * n)]
      · intro i hi j hj
        rw [src, dst, atByte_add, atByte_add]
        apply entry.sourceSeparate <;> rw [Nat.mul_succ] <;> omega
      · intro i hi j hj
        rw [ks, dst, atByte_add, atByte_add]
        apply entry.scratchSeparate <;> rw [Nat.mul_succ] <;> omega
    change CopyResult w (n + 1) s (runCopy w n next)
    by_cases done : n = 0
    · subst n
      refine ⟨by first | exact first | simpa [runCopy] using first | simpa using first, control.live, ?_, ?_, keeps⟩
      · change (copyIndex next).toNat = _
        rw [indexNat, entry.limit]
        simp
      · change next.rip = _
        rw [control.pc, if_neg (by simpa using terminates), code]
        simp [BitVec.add_assoc]
    · have tail := ih next (tailEntry done)
      have remaining := tail.writes
      rw [src, dst, ks] at remaining
      have total : w.bytes + w.bytes * n = w.bytes * (n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      have fits : w.bytes + w.bytes * n ≤ 2 ^ 64 := by
        have limit := (w.limit s).isLt
        have shape := entry.limit
        rw [total]
        omega
      have add := first.append remaining fits
        (fun i hi => distance_of_disjoint _ _ _ fun j hj => entry.sourceSeparate _ (by omega) _ (by omega))
        (fun i hi => distance_of_disjoint _ _ _ fun j hj => entry.scratchSeparate _ (by omega) _ (by omega))
      rw [total] at add
      refine ⟨add, tail.live, tail.index.trans (congrArg BitVec.toNat limitNext), ?_, ?_⟩
      · rw [tail.pc, control.pc, if_pos (terminates.mpr done), onLoop]
        simp [done]
      · intro r rcx rax
        exact (tail.keeps r rcx rax).trans (keeps r rcx rax)

end Crypto.ChaCha20.X86_64
