import Proofs.X25519.X86SwapMask

namespace Crypto.X25519.Ladder.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (step_mov)
open Crypto.X25519Cswap (maskWord)

private theorem count_eq (s : Cpu) :
    Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = (s.regs.get .rcx).toNat % 64 := by
  rw [show s.getReg .b .rcx = s.regs.get .rcx &&& 255#64 by rfl]
  simp only [Flags.shiftCount, BitVec.toNat_setWidth, BitVec.toNat_and]
  change (((s.regs.get .rcx).toNat &&& 255) % 256) % 64 = _
  rw [show (s.regs.get .rcx).toNat &&& 255 = (s.regs.get .rcx).toNat % 256 from
    Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod, Nat.mod_mod_of_dvd _ (by decide : 64 ∣ 256)]

@[local simp] private theorem qMask (word : Val) : word &&& Size.q.mask = word := BitVec.and_allOnes

private abbrev ScalarView (s : Cpu) : Regs × Val × Mem × Option MsErr :=
  (s.regs, s.rip, s.mem, s.ms)

private theorem set_current_value (r : GPR) (regs : Regs) : regs.set r (regs.get r) = regs := by
  cases regs
  cases r <;> rfl

set_option maxHeartbeats 1200000 in
theorem shift_limb (s : Cpu) (live : s.ms = none) :
    ScalarView (step shiftLimb s) =
      (s.regs.set .r14 (s.regs.get .r14 >>> ((s.regs.get .rcx).toNat % 64)),
        s.rip + 3, s.mem, none) := by
  simp only [shiftLimb, step, Cpu.stopped, live, Op.lockIllegal, Bool.false_eq_true, if_false,
    Option.isSome_none, count_eq]
  by_cases zero : (s.regs.get .rcx).toNat % 64 = 0 <;>
    simp_all [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView, set_current_value]

set_option maxHeartbeats 1400000 in
theorem narrow_limb (s : Cpu) (live : s.ms = none) :
    ScalarView (step maskBit s) =
      (s.regs.set .r14 (BitVec.ofNat 64 ((s.regs.get .r14).getLsbD 0).toNat), s.rip + 4, s.mem, none) := by
  have mask : Size.d.mask &&& 1#64 = 1#64 := rfl
  have low : 1#64 &&& Size.d.mask = 1#64 := rfl
  have bit : s.regs.get .r14 &&& 1#64 = BitVec.ofNat 64 ((s.regs.get .r14).getLsbD 0).toNat := by
    rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
    cases (s.regs.get .r14).getLsbD 0 <;> decide +kernel
  have narrow (b : Bool) : BitVec.ofNat 64 b.toNat &&& Size.d.mask = BitVec.ofNat 64 b.toNat := by
    cases b <;> decide +kernel
  simp (config := {decide := true}) [maskBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView, BitVec.and_assoc, mask, low, bit, narrow]

theorem selected_bit (s : Cpu) (live : s.ms = none) (scalar : Nat) (i : Fin 255)
    (word : s.regs.get .r14 = scalarLimb scalar (i.val / 64))
    (count : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    ScalarView (step maskBit (step shiftLimb s)) =
      (s.regs.set .r14 (BitVec.ofNat 64 (scalar.testBit i.val).toNat), s.rip + 7, s.mem, none) := by
  let mid := step shiftLimb s
  have fields := shift_limb s live
  have midLive : mid.ms = none := congrArg (fun x => x.2.2.2) fields
  have regs : mid.regs = s.regs.set .r14 (s.regs.get .r14 >>> ((s.regs.get .rcx).toNat % 64)) :=
    congrArg Prod.fst fields
  have pc : mid.rip = s.rip + 3 := congrArg (fun x => x.2.1) fields
  have mem : mid.mem = s.mem := congrArg (fun x => x.2.2.1) fields
  have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
  rw [narrow_limb mid midLive, regs, pc, mem, Regs.get_set_same, Regs.set_set_same,
    word, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, BitVec.getLsbD_ushiftRight,
    Nat.add_zero, scalar_bit scalar i, BitVec.add_assoc]
  rfl

private theorem xor_previous (s : Cpu) (live : s.ms = none) :
    ScalarView (step xorPrevious s) =
      (s.regs.set .r13 (s.regs.get .r13 ^^^ s.regs.get .r14), s.rip + 3, s.mem, none) := by
  simp (config := {decide := true}) [xorPrevious, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.undefBit, Cpu.setFlags, Value.trunc, Value.writeView]

private theorem copy_mask (s : Cpu) (live : s.ms = none) :
    ScalarView (step copyMask s) =
      (s.regs.set .rbx (s.regs.get .r13), s.rip + 3, s.mem, none) := by
  simp (config := {decide := true}) [copyMask, step_mov, live, wellFormed2, Operand.isMem, Operand.locked,
    Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Value.writeView, Value.trunc]

private theorem negate_mask (s : Cpu) (live : s.ms = none) :
    ScalarView (step negateMask s) =
      (s.regs.set .rbx (-s.regs.get .rbx), s.rip + 3, s.mem, none) := by
  simp (config := {decide := true}) [negateMask, step, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Value.trunc, Value.writeView, Flags.subResult]

theorem mask_from_bit (s : Cpu) (live : s.ms = none) (current previous : Bool)
    (next : s.regs.get .r14 = BitVec.ofNat 64 current.toNat)
    (old : s.regs.get .r13 = BitVec.ofNat 64 previous.toNat) :
    let out := execute [xorPrevious, copyMask, negateMask] s
    out.regs.get .rbx = maskWord (previous != current) ∧ out.regs.get .r14 = s.regs.get .r14 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 9 := by
  let x := step xorPrevious s
  let copied := step copyMask x
  have a := xor_previous s live
  have b := copy_mask x (congrArg (fun v => v.2.2.2) a)
  have c := negate_mask copied (congrArg (fun v => v.2.2.2) b)
  have xa := congrArg Prod.fst a
  have xb := congrArg Prod.fst b
  have xc := congrArg Prod.fst c
  have ma := congrArg (fun v => v.2.2.1) a
  have mb := congrArg (fun v => v.2.2.1) b
  have mc := congrArg (fun v => v.2.2.1) c
  have pa := congrArg (fun v => v.2.1) a
  have pb := congrArg (fun v => v.2.1) b
  have pc := congrArg (fun v => v.2.1) c
  have lc := congrArg (fun v => v.2.2.2) c
  change x.regs = _ at xa
  change copied.regs = _ at xb
  change (step negateMask copied).regs = _ at xc
  change x.mem = _ at ma
  change copied.mem = _ at mb
  change (step negateMask copied).mem = _ at mc
  change x.rip = _ at pa
  change copied.rip = _ at pb
  change (step negateMask copied).rip = _ at pc
  change (step negateMask copied).ms = none at lc
  change (step negateMask copied).regs.get .rbx = _ ∧ (step negateMask copied).regs.get .r14 = _ ∧
    (step negateMask copied).regs.get .rsp = _ ∧ (step negateMask copied).mem = _ ∧
    (step negateMask copied).ms = _ ∧ (step negateMask copied).rip = _
  rw [mc, mb, ma, pc, pb, pa, lc, xc, xb, xa]
  simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne, BitVec.add_assoc]
  rw [old, next]
  have value : -(BitVec.ofNat 64 previous.toNat ^^^ BitVec.ofNat 64 current.toNat) =
      maskWord (previous != current) := by cases previous <;> cases current <;> decide +kernel
  refine ⟨value, trivial, trivial, trivial, trivial, ?_⟩
  rfl

private theorem fetch_limb (s : Cpu) (live : s.ms = none) :
    step fetchLimb s = {s with
      regs := s.regs.set .r14 (s.readMem .q (scalarOperand.addr s (s.rip + 4)))
      rip := s.rip + 4} := by
  rw [fetchLimb, step_mov s _ _ _ live rfl rfl]
  simp [Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc]

private theorem copy_count (s : Cpu) (live : s.ms = none) :
    step copyCount s = {s with
      regs := s.regs.set .rcx (s.regs.get .r12 &&& 0xffffffff#64)
      rip := s.rip + 3} := by
  simp [copyCount, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, BitVec.and_assoc]

theorem read_scalar_limb (s : Cpu) (live : s.ms = none) (scalar : Nat) (i : Fin 255)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (limb : s.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64)) :
    let out := execute (indexCode ++ wordCode) s
    out.regs.get .r14 = scalarLimb scalar (i.val / 64) ∧
      out.regs.get .rcx = BitVec.ofNat 64 i.val ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧ out.ms = none ∧ out.rip = s.rip + 14 := by
  let indexed := execute indexCode s
  have first := index_effect s live
  have ready : indexed.ms = none := congrArg (fun v => v.2.2.2) first
  have regs : indexed.regs = s.regs.set .rax (s.regs.get .r12 >>> (6 : Nat)) := congrArg Prod.fst first
  have pc : indexed.rip = s.rip + 7 := congrArg (fun v => v.2.1) first
  have mem : indexed.mem = s.mem := congrArg (fun v => v.2.2.1) first
  have fetch := fetch_limb indexed ready
  have address := scalar_address s live i index (indexed.rip + 4)
  have value : indexed.readMem .q (limbAddress s i.val) = scalarLimb scalar (i.val / 64) := by
    change indexed.mem.readSize .q _ = _
    rw [mem]
    exact limb
  have small : BitVec.ofNat 64 i.val &&& 0xffffffff#64 = BitVec.ofNat 64 i.val := by
    have fit : i.val < 2 ^ 32 := by have := i.isLt; omega
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2 ^ 64)]
    exact (Nat.and_two_pow_sub_one_eq_mod i.val 32).trans (Nat.mod_eq_of_lt fit)
  have run : execute (indexCode ++ wordCode) s = step copyCount (step fetchLimb indexed) := by
    unfold execute indexed wordCode
    rw [List.foldl_append]
    rfl
  rw [run, fetch, copy_count _ (by exact ready), address, value]
  simp (config := {decide := true}) [regs, pc, mem, ready, Regs.get_set_ne, Regs.get_set_same,
    index, small, BitVec.add_assoc]

theorem scalar_setup_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (fixed : r = .r12 ∨ r = .rbp) :
    (execute (indexCode ++ wordCode) s).regs.get r = s.regs.get r := by
  let indexed := execute indexCode s
  have first := index_effect s live
  have liveI : indexed.ms = none := congrArg (fun v => v.2.2.2) first
  have regsI : indexed.regs = s.regs.set .rax (s.regs.get .r12 >>> (6 : Nat)) := congrArg Prod.fst first
  have load := fetch_limb indexed liveI
  have run : execute (indexCode ++ wordCode) s = step copyCount (step fetchLimb indexed) := by
    unfold execute indexed wordCode
    rw [List.foldl_append]
    rfl
  rw [run, load, copy_count _ (by exact liveI), regsI]
  rcases fixed with rfl | rfl <;> simp (config := {decide := true}) only [Regs.get_set_ne]

theorem mask_tail_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (fixed : r = .r12 ∨ r = .rbp) :
    (execute [xorPrevious, copyMask, negateMask] s).regs.get r = s.regs.get r := by
  let x := step xorPrevious s
  let b := step copyMask x
  have a := xor_previous s live
  have ab := copy_mask x (congrArg (fun v => v.2.2.2) a)
  have bc := negate_mask b (congrArg (fun v => v.2.2.2) ab)
  have frameA : x.regs = _ := congrArg Prod.fst a
  have frameB : b.regs = _ := congrArg Prod.fst ab
  have frameC : (step negateMask b).regs = _ := congrArg Prod.fst bc
  change (step negateMask b).regs.get r = _
  rw [frameC, frameB, frameA]
  rcases fixed with rfl | rfl <;> simp (config := {decide := true}) only [Regs.get_set_ne]

end Crypto.X25519.Ladder.X86_64
