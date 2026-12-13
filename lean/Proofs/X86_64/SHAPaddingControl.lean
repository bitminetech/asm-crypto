import Proofs.X86_64.SHAZeroPadding
import Proofs.X86_64.Length

namespace Crypto.X86_64.SHA

open X86

theorem length_fragment (base : Val) (ops : LengthCode) (off : Nat) (s : Cpu)
    (live : s.stopped = false) (code : ImageLoaded base s)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (positive : ∀ p ∈ ops, 0 < p.2)
    (bound : off + (ops.map Prod.snd).sum ≤ functionBytes)
    (decode : (straightOffsets off (lengthInstrs ops)).mapM (decodeAt image) =
      some (lengthInstrs ops)) :
    ∃ out, LoadedSteps base (lengthInstrs ops) s out ∧ out.stopped = false ∧
      out.rip = base + BitVec.ofNat 64 (off + (ops.map Prod.snd).sum) ∧
      out.mem = s.mem ∧ out.regs = lengthRegs ops s.regs := by
  induction ops generalizing s off with
  | nil => exact ⟨s, .nil s, live, by simpa using pc, rfl, rfl⟩
  | cons p tail ih =>
    let i : Instr := ⟨p.1.op, p.2⟩
    have decoded : decodeAt image off = some i ∧
        (straightOffsets (off + p.2) (lengthInstrs tail)).mapM (decodeAt image) =
          some (lengthInstrs tail) := by
      simp only [lengthInstrs, List.map_cons, straightOffsets, List.mapM_cons] at decode
      change (decodeAt image off >>= fun head =>
        ((straightOffsets (off + p.2) (lengthInstrs tail)).mapM (decodeAt image)) >>= fun rest =>
        some (head :: rest)) = some (i :: lengthInstrs tail) at decode
      cases h : decodeAt image off <;> cases t :
        (straightOffsets (off + p.2) (lengthInstrs tail)).mapM (decodeAt image) <;>
        simp_all
    have hlen := positive p List.mem_cons_self
    change off + (p.2 + (tail.map Prod.snd).sum) ≤ _ at bound
    have run := loadedOne base s i off code live pc (by omega)
      (show off + p.2 ≤ functionBytes from by omega) decoded.1
    obtain ⟨ok, rip, regs, mem⟩ := length_step p.1 s p.2 (noError s live)
    let t := X86.step i s
    have tCode : ImageLoaded base t := by
      intro k hk
      rw [show t.mem = s.mem from mem]
      exact code k hk
    have tLive : t.stopped = false := by simp [Cpu.stopped, show t.ms = none from ok]
    have tPc : t.rip = base + BitVec.ofNat 64 (off + p.2) := by
      rw [show t.rip = _ from rip, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    obtain ⟨out, rest, alive, next, frame, outRegs⟩ := ih (off + p.2) t
      tLive tCode tPc (fun q h => positive q (List.mem_cons_of_mem _ h))
      (by omega) decoded.2
    exact ⟨out, run.append rest, alive, by simpa [Nat.add_assoc] using next,
      frame.trans mem, outRegs.trans (congrArg (lengthRegs tail) regs)⟩

def prepareLength : LengthCode :=
  [(.mov .r8 .rcx, 3), (.shr6 .r8, 4), (.mov .r9 .rcx, 3), (.and63 .r9, 4),
   (.mov .r10 .r8, 3), (.shl6 .r10, 4), (.add .r10 .rdx, 3), (.clear .rax, 2)]

private theorem prepare_decodes :
    (straightOffsets 0x46 (lengthInstrs prepareLength)).mapM (decodeAt image) =
      some (lengthInstrs prepareLength) := by decide +kernel

private theorem divide64 (x : Val) : x >>> 6 = BitVec.ofNat 64 (x.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
  simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

private theorem modulo64 (x : Val) : x &&& 63 = BitVec.ofNat 64 (x.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  change x.toNat &&& (2 ^ 6 - 1) = x.toNat % 64 % 2^64
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show x.toNat % 64 < 2^64 by omega)]

private theorem blockOffset (x : Val) :
    (x >>> 6) <<< 6 = BitVec.ofNat 64 (x.toNat / 64 * 64) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]

/-- The fetched register-only prefix establishes the two public counters,
the source of the tail copy, and its initial index. -/
theorem padding_length_loaded (base : Val) (s : Cpu) (code : ImageLoaded base s)
    (live : s.stopped = false) (pc : s.rip = base + 0x46) :
    ∃ out, LoadedSteps base (lengthInstrs prepareLength) s out ∧
      out.stopped = false ∧ out.rip = base + 0x60 ∧ out.mem = s.mem ∧
      out.regs = ((((s.regs.set .r8 (BitVec.ofNat 64 ((s.regs.get .rcx).toNat / 64))).set
        .r9 (BitVec.ofNat 64 ((s.regs.get .rcx).toNat % 64))).set
        .r10 (s.regs.get .rdx + BitVec.ofNat 64 ((s.regs.get .rcx).toNat / 64 * 64))).set .rax 0) := by
  have positive : ∀ p ∈ prepareLength, 0 < p.2 := by
    intro p member
    exact of_decide_eq_true (List.all_eq_true.mp
      (show prepareLength.all (fun p => decide (0 < p.2)) = true by decide) p member)
  obtain ⟨out, run, ok, rip, mem, regs⟩ := length_fragment base prepareLength 0x46 s
    live code pc positive (by decide) prepare_decodes
  refine ⟨out, run, ok, rip, mem, regs.trans ?_⟩
  simp [lengthRegs, prepareLength, LengthOp.eval, Regs.get_set_ne, Regs.get_set_same,
    Regs.set_set_same, BitVec.add_comm]
  rw [show (s.regs.get .rcx &&& 63#64) = _ from modulo64 _, blockOffset, divide64]

theorem prepare_length_no_data (i : Instr) (h : i ∈ lengthInstrs prepareLength) (s : Cpu) :
    accessTrace i s = some [] := by
  simp only [prepareLength, lengthInstrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


theorem length_trace_eq {base ops s t out other left right}
    (l : ObservedSteps base (lengthInstrs ops) s out left)
    (r : ObservedSteps base (lengthInstrs ops) t other right)
    (spPreserved : ∀ p ∈ ops, ∀ regs, (p.1.eval regs).get .rsp = regs.get .rsp)
    (noData : ∀ i ∈ lengthInstrs ops, ∀ v, accessTrace i v = some [])
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : left = right := by
  refine (l.straight_trace_eq r ?_ pc sp).1
  intro i member v live
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp member
  obtain ⟨_,next,regs,_⟩ := length_step p.1 v p.2 (noError v live)
  exact ⟨next,by rw [regs,spPreserved p pm],noData _ (List.mem_map_of_mem pm) v⟩

theorem prepare_length_trace_eq {base s t out other left right}
    (l : ObservedSteps base (lengthInstrs prepareLength) s out left)
    (r : ObservedSteps base (lengthInstrs prepareLength) t other right)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : left = right := by
  apply length_trace_eq l r ?_ prepare_length_no_data pc sp
  intro pair member regs
  simp only [prepareLength,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [LengthOp.eval,Regs.get_set_ne]

end Crypto.X86_64.SHA
