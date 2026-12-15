import Proofs.Secp256k1PointMul.X86Mask

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (q_trunc)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses dataEvents data_grants_of_events)

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

def selectAddress (s : Cpu) := s.regs.get .rsp + s.regs.get .rcx * 8#64
def selectOther (s : Cpu) := selectAddress s + 96#64

structure SelectAddresses (s : Cpu) : Prop where
  left : canonical (selectAddress s) = true
  leftEnd : canonical (selectAddress s + 7#64) = true
  right : canonical (selectOther s) = true
  rightEnd : canonical (selectOther s + 7#64) = true

structure SelectView (s out : Cpu) (i : Fin 12) (bit : Bool) : Prop where
  memory : out.mem = s.mem.writeSize .q (selectAddress s)
    (s.mem.readSize .q (if bit then selectOther s else selectAddress s))
  cursor : out.regs.get .rcx = BitVec.ofNat 64 (i.val + 1)
  mask : out.regs.get .rax = s.regs.get .rax
  pc : out.rip = s.rip + if i.val + 1 < 12 then 0#64 else 29#64
  live : out.ms = none
  frame : ∀ r, r ≠ .rdx → r ≠ .rsi → r ≠ .rcx → out.regs.get r = s.regs.get r

private theorem cursor_next (i : Fin 12) :
    Value.writeView .d (BitVec.ofNat 64 i.val) (Flags.addResult .d (Value.trunc .d (BitVec.ofNat 64 i.val)) 1) =
      BitVec.ofNat 64 (i.val + 1) := by
  revert i
  decide +kernel

private theorem select_branch (i : Fin 12) (flags : Flags) :
    Cc.b.eval (Flags.sub .d (Value.trunc .d (BitVec.ofNat 64 (i.val + 1))) 12#64 flags) =
      decide (i.val + 1 < 12) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult]
  have h : ∀ j : Fin 12,
      Flags.subCF .d (Value.trunc .d (BitVec.ofNat 64 (j.val + 1))) 12#64 = decide (j.val + 1 < 12) := by
    decide +kernel
  exact h i


private def selectCore : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩,
   ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩,
   ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩,
   ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.mem (selectEA 0)) (.reg .rdx), 4⟩]

private def selectCounter : List Instr :=
  [⟨.un .inc .d (.reg .rcx), 2⟩, ⟨.bin .cmp .d (.reg .rcx) (.imm 12), 3⟩]

private def selectBranch : Instr := ⟨.jcc .b (-29#64), 2⟩

private abbrev view (s : Cpu) : Regs × Val × Mem × Option MsErr := (s.regs, s.rip, s.mem, s.ms)

private theorem load_view (s : Cpu) (dst : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    view (step ⟨.mov .q (.reg dst) (.mem (selectEA disp)), len⟩ s) =
      (s.regs.set dst (s.mem.readSize .q (selectAddress s + disp)), s.rip + BitVec.ofNat 64 len, s.mem, none) := by
  rw [step_mov_reg_mem .q dst _ live rfl]
  simp [view, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Scale.toVal, selectEA, selectAddress, Value.writeView_q, live]

private theorem store_view (s : Cpu) (live : s.ms = none) :
    view (step ⟨.mov .q (.mem (selectEA 0)) (.reg .rdx), 4⟩ s) =
      (s.regs, s.rip + 4#64, s.mem.writeSize .q (selectAddress s) (s.regs.get .rdx), none) := by
  simp [view, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Scale.toVal, q_trunc, selectEA, selectAddress]

private theorem bin_view (s : Cpu) (k : BinKind) (dst src : GPR)
    (known : k = .xor ∨ k = .and) (live : s.ms = none) :
    view (step ⟨.bin k .q (.reg dst) (.reg src), 3⟩ s) =
      (s.regs.set dst (if k = .xor then s.regs.get dst ^^^ s.regs.get src else
        s.regs.get dst &&& s.regs.get src), s.rip + 3#64, s.mem, none) := by
  rcases known with rfl | rfl <;>
    simp [view, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
      Value.writeView_q, q_trunc]

private theorem select_core (s : Cpu) (live : s.ms = none) :
    let l := s.mem.readSize .q (selectAddress s)
    let r := s.mem.readSize .q (selectOther s)
    let v := (r ^^^ l) &&& s.regs.get .rax
    view (execute selectCore s) =
      ((((((s.regs.set .rdx l).set .rsi r).set .rsi (r ^^^ l)).set .rsi v).set .rdx (l ^^^ v)),
         s.rip + 22#64, s.mem.writeSize .q (selectAddress s) (l ^^^ v), none) := by
  let l := s.mem.readSize .q (selectAddress s)
  let r := s.mem.readSize .q (selectOther s)
  let v := (r ^^^ l) &&& s.regs.get .rax
  let first := step ⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩ s
  let second := step ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩ first
  let third := step ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩ second
  let fourth := step ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩ third
  let fifth := step ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩ fourth
  have a₀ : view first = (s.regs.set .rdx (s.mem.readSize .q (selectAddress s + 0#64)),
      s.rip + 4#64, s.mem, none) := load_view s .rdx 0 4 live
  have a : view first = (s.regs.set .rdx l, s.rip + 4#64, s.mem, none) := by
    rw [BitVec.add_zero] at a₀
    exact a₀
  have ra : first.regs = _ := congrArg Prod.fst a
  have b' := load_view first .rsi 96 5 (congrArg (fun x => x.2.2.2) a)
  have b : view second = ((s.regs.set .rdx l).set .rsi r, s.rip + 9#64, s.mem, none) := by
    change _ = _
    rw [show view second = _ from b']
    have addr : selectAddress first = selectAddress s := by
      unfold selectAddress
      rw [ra]
      simp (config := {decide := true}) [Regs.get_set_ne]
    rw [ra, show first.mem = s.mem from congrArg (fun x => x.2.2.1) a,
      show first.rip = s.rip + 4#64 from congrArg (fun x => x.2.1) a, addr, BitVec.add_assoc]
    rfl
  have rb : second.regs = _ := congrArg Prod.fst b
  have c' := bin_view second .xor .rsi .rdx (Or.inl rfl) (congrArg (fun x => x.2.2.2) b)
  have c : view third = (((s.regs.set .rdx l).set .rsi r).set .rsi (r ^^^ l), s.rip + 12#64, s.mem, none) := by
    rw [show view third = _ from c']
    simp (config := {decide := true}) only [rb, show second.mem = s.mem from congrArg (fun x => x.2.2.1) b,
      show second.rip = s.rip + 9#64 from congrArg (fun x => x.2.1) b,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, if_pos rfl]
    rfl
  have rc : third.regs = _ := congrArg Prod.fst c
  have d' := bin_view third .and .rsi .rax (Or.inr rfl) (congrArg (fun x => x.2.2.2) c)
  have d : view fourth =
      ((((s.regs.set .rdx l).set .rsi r).set .rsi (r ^^^ l)).set .rsi v, s.rip + 15#64, s.mem, none) := by
    rw [show view fourth = _ from d']
    simp (config := {decide := true}) only [rc, show third.mem = s.mem from congrArg (fun x => x.2.2.1) c,
      show third.rip = s.rip + 12#64 from congrArg (fun x => x.2.1) c,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, if_neg (by decide : BinKind.and ≠ .xor)]
    rfl
  have rd : fourth.regs = _ := congrArg Prod.fst d
  have e' := bin_view fourth .xor .rdx .rsi (Or.inl rfl) (congrArg (fun x => x.2.2.2) d)
  have e : view fifth =
      (((((s.regs.set .rdx l).set .rsi r).set .rsi (r ^^^ l)).set .rsi v).set .rdx (l ^^^ v),
        s.rip + 18#64, s.mem, none) := by
    rw [show view fifth = _ from e']
    simp (config := {decide := true}) only [rd, show fourth.mem = s.mem from congrArg (fun x => x.2.2.1) d,
      show fourth.rip = s.rip + 15#64 from congrArg (fun x => x.2.1) d,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, if_pos rfl]
    rfl
  have rf : fifth.regs = _ := congrArg Prod.fst e
  have out := store_view fifth (congrArg (fun x => x.2.2.2) e)
  change view (step ⟨.mov .q (.mem (selectEA 0)) (.reg .rdx), 4⟩ fifth) = _
  rw [out]
  simp (config := {decide := true}) only [rf, show fifth.mem = s.mem from congrArg (fun x => x.2.2.1) e,
    show fifth.rip = s.rip + 18#64 from congrArg (fun x => x.2.1) e,
    selectAddress, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
  rfl

private theorem input_word (i : Fin 12) :
    Value.trunc .d (BitVec.ofNat 64 i.val) = BitVec.ofNat 64 i.val := by revert i; decide +kernel

private def increment : Instr := ⟨.un .inc .d (.reg .rcx), 2⟩
private def compare : Instr := ⟨.bin .cmp .d (.reg .rcx) (.imm 12), 3⟩

private theorem increment_view (s : Cpu) (i : Fin 12) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    view (step increment s) =
      (s.regs.set .rcx (BitVec.ofNat 64 (i.val + 1)), s.rip + 2#64, s.mem, none) := by
  simp [increment, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, view, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, index, cursor_next]
  exact congrArg (s.regs.set .rcx) (cursor_next i)

private theorem compare_view (s : Cpu) (i : Fin 12) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 (i.val + 1)) :
    view (step compare s) = (s.regs, s.rip + 3#64, s.mem, none) ∧
      Cc.b.eval (step compare s).flags = decide (i.val + 1 < 12) := by
  constructor
  · simp [compare, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, view]
  · have flags := select_branch i s.flags
    simpa [compare, step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.undefBit, Cpu.setRip, index, Value.trunc] using flags

private theorem select_counter (s : Cpu) (i : Fin 12) (live : s.ms = none)
    (index : s.regs.get .rcx = BitVec.ofNat 64 i.val) :
    let out := execute selectCounter s
    view out = (s.regs.set .rcx (BitVec.ofNat 64 (i.val + 1)), s.rip + 5#64, s.mem, none) ∧
      Cc.b.eval out.flags = decide (i.val + 1 < 12) := by
  let a := step increment s
  have first := increment_view s i live index
  have updated : a.regs = _ := congrArg Prod.fst first
  have count : a.regs.get .rcx = BitVec.ofNat 64 (i.val + 1) := by rw [updated, Regs.get_set_same]
  have after := compare_view a i (congrArg (fun q => q.2.2.2) first) count
  change view (step compare a) = _ ∧ Cc.b.eval (step compare a).flags = _
  refine ⟨?_, after.2⟩
  rw [after.1, updated, show a.rip = _ from congrArg (fun q => q.2.1) first,
    show a.mem = s.mem from congrArg (fun q => q.2.2.1) first, BitVec.add_assoc]
  rfl

theorem select_effect (s : Cpu) (i : Fin 12) (bit : Bool) (live : s.ms = none) (addresses : SelectAddresses s)
    (cursor : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (maskValue : s.regs.get .rax = if bit then -1#64 else 0#64)
    (pcAddress : canonical s.rip = true) :
    SelectView s (execute select s) i bit := by
  let mid := execute selectCore s
  let tail := execute selectCounter mid
  have stage : select = selectCore ++ selectCounter ++ [selectBranch] := by decide +kernel
  have core := select_core s live
  have midPC : mid.rip = s.rip + 22#64 := congrArg (fun q => q.2.1) core
  have midLive : mid.ms = none := congrArg (fun q => q.2.2.2) core
  have midCursor : mid.regs.get .rcx = BitVec.ofNat 64 i.val := by
    have regs : mid.regs = _ := congrArg Prod.fst core
    rw [regs]
    simpa (config := {decide := true}) [Regs.get_set_ne] using cursor
  obtain ⟨finish, control⟩ := select_counter mid i midLive midCursor
  have tailPC : tail.rip = mid.rip + 5#64 := congrArg (fun q => q.2.1) finish
  have tailLive : tail.ms = none := congrArg (fun q => q.2.2.2) finish
  have target : tail.rip + 2#64 + (-29#64) = s.rip := by rw [tailPC, midPC]; bv_omega
  rw [stage, show execute (selectCore ++ selectCounter ++ [selectBranch]) s = step selectBranch tail from by
    unfold execute tail mid
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, execute]]
  unfold selectBranch
  rw [step_jcc _ _ tailLive (by intro _; rwa [target])]
  have tailRegs : tail.regs = _ := congrArg Prod.fst finish
  have coreRegs : mid.regs = _ := congrArg Prod.fst core
  have maskEq : -(if bit then 1#64 else 0#64) = if bit then -1#64 else 0#64 := by cases bit <;> rfl
  have value := select_word bit (s.mem.readSize .q (selectAddress s)) (s.mem.readSize .q (selectOther s))
  rw [maskEq] at value
  refine ⟨?_, ?_, ?_, ?_, tailLive, ?_⟩
  · change tail.mem = _
    have tm : tail.mem = mid.mem := congrArg (fun q => q.2.2.1) finish
    have mm : mid.mem = _ := congrArg (fun q => q.2.2.1) core
    rw [tm, mm, maskValue, value]
    cases bit <;> rfl
  · change tail.regs.get .rcx = _
    rw [tailRegs, Regs.get_set_same]
  · change tail.regs.get .rax = _
    rw [tailRegs, coreRegs]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · change (if Cc.b.eval tail.flags then tail.rip + 2#64 + (-29#64) else tail.rip + 2#64) = _
    have guard : Cc.b.eval tail.flags = _ := control
    rw [guard, target, tailPC, midPC]
    by_cases more : i.val + 1 < 12 <;> simp [more, BitVec.add_assoc]
  · intro r a b c
    change tail.regs.get r = s.regs.get r
    rw [tailRegs, coreRegs]
    simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c]


theorem select_data (s : Cpu) (live : s.ms = none) :
    dataEvents select s =
      some [⟨false, selectAddress s, 8⟩, ⟨false, selectOther s, 8⟩, ⟨true, selectAddress s, 8⟩] := by
  let first := step ⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩ s
  let second := step ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩ first
  let third := step ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩ second
  let fourth := step ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩ third
  let fifth := step ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩ fourth
  have one := load_view s .rdx 0 4 live
  have two := load_view first .rsi 96 5 (congrArg (fun q => q.2.2.2) one)
  have three := bin_view second .xor .rsi .rdx (Or.inl rfl) (congrArg (fun q => q.2.2.2) two)
  have four := bin_view third .and .rsi .rax (Or.inr rfl) (congrArg (fun q => q.2.2.2) three)
  have five := bin_view fourth .xor .rdx .rsi (Or.inl rfl) (congrArg (fun q => q.2.2.2) four)
  have r₁ : first.regs = _ := congrArg Prod.fst one
  have r₂ : second.regs = _ := congrArg Prod.fst two
  have r₃ : third.regs = _ := congrArg Prod.fst three
  have r₄ : fourth.regs = _ := congrArg Prod.fst four
  have r₅ : fifth.regs = _ := congrArg Prod.fst five
  have left : localAccesses s ⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩ =
      some [⟨false, selectAddress s, 8⟩] := by
    change some [(⟨false, (selectEA 0).addr s (s.rip + 4#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp [Ea.addr, Ea.offset, selectEA, selectAddress, Scale.toVal]
  have right : localAccesses first ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩ =
      some [⟨false, selectOther s, 8⟩] := by
    change some [(⟨false, (selectEA 96).addr first (first.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp (config := {decide := true}) [Ea.addr, Ea.offset, selectEA, selectAddress,
      selectOther, Scale.toVal, r₁, Regs.get_set_ne]
  have writes : localAccesses fifth ⟨.mov .q (.mem (selectEA 0)) (.reg .rdx), 4⟩ =
      some [⟨true, selectAddress s, 8⟩] := by
    change some [(⟨true, (selectEA 0).addr fifth (fifth.rip + 4#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    simp (config := {decide := true}) [Ea.addr, Ea.offset, selectEA, selectAddress, Scale.toVal,
      r₅, r₄, r₃, r₂, r₁, Regs.get_set_ne]
  rw [select_exact]
  simp only [dataEvents, left, Option.bind_some, Option.map_some]
  have firstAccess : localAccesses first ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩ = _ := right
  have access₃ : localAccesses second ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩ = some [] := rfl
  have access₄ : localAccesses third ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩ = some [] := rfl
  have access₅ : localAccesses fourth ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩ = some [] := rfl
  have access₇ (u : Cpu) : localAccesses u ⟨.un .inc .d (.reg .rcx), 2⟩ = some [] := rfl
  have access₈ (u : Cpu) : localAccesses u ⟨.bin .cmp .d (.reg .rcx) (.imm 12), 3⟩ = some [] := rfl
  have access₉ (u : Cpu) : localAccesses u ⟨.jcc .b (-29#64), 2⟩ = some [] := rfl
  simp only [show step ⟨.mov .q (.reg .rdx) (.mem (selectEA 0)), 4⟩ s = first from rfl,
    firstAccess, show step ⟨.mov .q (.reg .rsi) (.mem (selectEA 96)), 5⟩ first = second from rfl,
    access₃, show step ⟨.bin .xor .q (.reg .rsi) (.reg .rdx), 3⟩ second = third from rfl,
    access₄, show step ⟨.bin .and .q (.reg .rsi) (.reg .rax), 3⟩ third = fourth from rfl,
    access₅, show step ⟨.bin .xor .q (.reg .rdx) (.reg .rsi), 3⟩ fourth = fifth from rfl,
    writes, access₇, access₈, access₉, Option.bind_some, Option.map_some]
  rfl

theorem select_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (readL : ∀ p, DataByte ⟨false, selectAddress s, 8⟩ p → canonical p = true ∧ a.readable p)
    (readR : ∀ p, DataByte ⟨false, selectOther s, 8⟩ p → canonical p = true ∧ a.readable p)
    (write : ∀ p, DataByte ⟨true, selectAddress s, 8⟩ p → canonical p = true ∧ a.writable p) :
    DataGrants a select s := by
  apply data_grants_of_events (select_data s live)
  intro action found p hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl
  · exact readL p hit
  · exact readR p hit
  · exact write p hit

theorem select_replay {base : Val} {a : Authority} {s : Cpu} (w : Work base a s) (pc : s.rip = base + 344#64)
    (i : Fin 12) (bit : Bool) (cursor : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (maskValue : s.regs.get .rax = if bit then -1#64 else 0#64)
    (readL : ∀ p, DataByte ⟨false, selectAddress s, 8⟩ p → canonical p = true ∧ a.readable p)
    (readR : ∀ p, DataByte ⟨false, selectOther s, 8⟩ p → canonical p = true ∧ a.readable p)
    (write : ∀ p, DataByte ⟨true, selectAddress s, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family base) a s (parentTrace select s) (execute select s) ∧
      SelectView s (execute select s) i bit := by
  have addr : SelectAddresses s :=
    ⟨(readL _ ⟨0, by change 0 < 8; decide, by simp⟩).1, (readL _ ⟨7, by change 7 < 8; decide, rfl⟩).1,
     (readR _ ⟨0, by change 0 < 8; decide, by simp⟩).1, (readR _ ⟨7, by change 7 < 8; decide, rfl⟩).1⟩
  have effect := select_effect s i bit w.live addr cursor maskValue (pc.symm ▸ w.addr 344 (by decide))
  exact ⟨fragment_replay local_checked.2.2.1 pc (w.code .main) (w.executable .main)
    (select_grants s w.live readL readR write) effect.live, effect⟩

end Crypto.Secp256k1.PointMul.X86_64
