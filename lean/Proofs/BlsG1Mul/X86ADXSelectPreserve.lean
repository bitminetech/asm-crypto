import Proofs.BlsG1Mul.X86ADXSelectPrepared
import Proofs.X25519Invert.X86RoundFrame

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (DataByte byteView savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.X25519.Invert.X86_64 (jcc_regs)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000

private theorem core_preserves (s : Cpu) (live : s.ms = none) (r : GPR)
    (nC : r ≠ .rcx) (nD : r ≠ .rdx) :
    (execute selectCore s).regs.get r = s.regs.get r := by
  let a := step ⟨.mov .q (.reg .rdx) (.mem pointSlot),8⟩ s
  let b := step ⟨.mov .q (.reg .rcx) (.mem inputSlot),5⟩ a
  let c := execute maskCore b
  have f := point_load_view s live
  have g := input_load_view a (congrArg (fun q => q.2.2.2) f)
  have h := mask_core_effect b (congrArg (fun q => q.2.2.2) g)
  have k := point_store_view c (congrArg (fun q => q.2.2.2) h)
  rw [select_core_image]
  change (step ⟨.mov .q (.mem pointSlot) (.reg .rdx),8⟩ c).regs.get r = _
  rw [show (step _ c).regs = c.regs from congrArg Prod.fst k,
    show c.regs = _ from congrArg Prod.fst h,
    show b.regs = _ from congrArg Prod.fst g,
    show a.regs = _ from congrArg Prod.fst f]
  simp only [Regs.get_set_ne _ _ _ _ nC.symm,Regs.get_set_ne _ _ _ _ nD.symm]

private theorem step_preserves (s : Cpu) (i : Fin 18) (live : s.ms = none)
    (cursor : s.regs.get .r8 = BitVec.ofNat 64 (i.val * 8))
    (r : GPR) (nC : r ≠ .rcx) (nD : r ≠ .rdx) (n8 : r ≠ .r8) :
    (execute selectRound s).regs.get r = s.regs.get r := by
  let mid := execute selectCore s
  let tail := execute selectCounter mid
  have stage : selectRound = selectCore ++ selectCounter ++ [⟨.jcc .ne (-43#64),2⟩] := by
    rw [select_exact,selectCore,select_exact,selectCounter]
    rfl
  have core := select_core_frame s live
  have midCursor : mid.regs.get .r8 = BitVec.ofNat 64 (i.val * 8) := core.2.2.2.2.1.trans cursor
  obtain ⟨finish,_⟩ := select_counter_effect mid i core.2.1 midCursor
  have tailLive : tail.ms = none := congrArg (fun q => q.2.2.2) finish
  rw [stage, show execute (selectCore ++ selectCounter ++ [⟨.jcc .ne (-43#64),2⟩]) s =
      step ⟨.jcc .ne (-43#64),2⟩ tail from by
    unfold execute tail mid
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,execute]]
  change (step ⟨.jcc .ne (-43#64),2⟩ tail).regs.get r = _
  rw [jcc_regs _ _ _ tailLive,show tail.regs = _ from congrArg Prod.fst finish,
    Regs.get_set_ne _ _ _ _ n8.symm]
  exact core_preserves s live r nC nD

private theorem prefix_preserves {base : Val} {auth : Authority} (s : Cpu) (bit : Bool)
    (live : s.ms = none) (pc : s.rip = base+415#64)
    (cursor : s.regs.get .r8 = 0#64) (mask : s.regs.get .rax = if bit then -1#64 else 0#64)
    (target : canonical s.rip = true)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth) (rights : SelectorRights auth s)
    (n : Nat) (bound : n ≤ 18) (r : GPR) (nC : r ≠ .rcx) (nD : r ≠ .rdx) (n8 : r ≠ .r8) :
    (selectPrefix s n).regs.get r = s.regs.get r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prev := (selector_prefix s bit live pc cursor mask target code authority rights n (by omega)).2
    change (execute selectRound (selectPrefix s n)).regs.get r = _
    exact (step_preserves _ ⟨n,by omega⟩ prev.live prev.cursor r nC nD n8).trans (ih (by omega))

structure PreparedSelection (base : Val) (s t : Cpu) (i : Fin 256) : Prop where
  pc : t.rip = base+458#64
  live : t.ms = none
  sp : t.regs.get .rsp = s.regs.get .rsp
  stable : ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r8 → t.regs.get r = s.regs.get r
  value : pointValue (byteView t.mem) (s.regs.get .rsp+144#64) =
    pointValue (byteView s.mem) (if (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val
      then s.regs.get .rbp else s.regs.get .rsp+144#64)
  frame : ∀ p, ¬(pointRegion (s.regs.get .rsp+144#64)).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p

def preparedSelector (s : Cpu) : Cpu := selectPrefix (execute maskInstructions (execute inspect s)) 18

def preparedSelectorTrace (s : Cpu) : List Crypto.X86_64.Event :=
  (parentTrace inspect s ++ parentTrace maskInstructions (execute inspect s)) ++
    selectTrace (execute maskInstructions (execute inspect s)) 18

theorem prepared_selector {base : Val} {auth : Authority} (s : Cpu) (i : Fin 256)
    (pc : s.rip = base + 387#64) (live : s.ms = none)
    (counter : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (code : Crypto.X86_64.FieldReplay.loaded instructions base s)
    (authority : CodeAuthority instructions base auth)
    (scalarRead : ∀ p, DataByte ⟨false,scalarLimb s i,8⟩ p → canonical p = true ∧ auth.readable p)
    (selectorPC : canonical (base + 415#64) = true)
    (rights : SelectorRights auth s)
    (dstValid : (pointRegion (s.regs.get .rsp + 144#64)).Valid)
    (srcValid : (pointRegion (s.regs.get .rbp)).Valid)
    (apart : (pointRegion (s.regs.get .rsp + 144#64)).Disjoint (pointRegion (s.regs.get .rbp))) :
    LinkedReplay (family base) auth s (preparedSelectorTrace s) (preparedSelector s) ∧
      PreparedSelection base s (preparedSelector s) i := by
  let bit := (readLimbs s.mem (s.regs.get .r13)).value.testBit i.val
  let mid := execute maskInstructions (execute inspect s)
  obtain ⟨path,prepared⟩ := prepare_bit_replay i pc live counter code authority scalarRead
  have midPC : mid.rip = base+415#64 := by rw [prepared.pc,pc]; bv_omega
  have midCode := path.keeps_code ⟨authority.code,authority.separate⟩ code
  have midRights : SelectorRights auth mid := by
    refine ⟨?_,?_,?_⟩
    · intro k p; simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack] using rights.readPoint k p
    · intro k p; simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack] using rights.writePoint k p
    · intro k p; simpa only [show mid.regs.get .rbp = s.regs.get .rbp from prepared.point] using rights.readInput k p
  have dv : (pointRegion (mid.regs.get .rsp+144#64)).Valid := by rw [prepared.stack]; exact dstValid
  have sv : (pointRegion (mid.regs.get .rbp)).Valid := by rw [prepared.point]; exact srcValid
  have sep : (pointRegion (mid.regs.get .rsp+144#64)).Disjoint (pointRegion (mid.regs.get .rbp)) := by
    rw [prepared.stack,prepared.point]; exact apart
  have target : canonical mid.rip = true := midPC ▸ selectorPC
  have ⟨walk,done⟩ := selector_prefix mid bit prepared.live midPC prepared.cursor prepared.mask
    target midCode authority midRights 18 (by decide)
  have mem := selector_prefix_memory mid bit prepared.live midPC prepared.cursor prepared.mask
    target midCode authority midRights dv sv sep 18 (by decide)
  have val := selector_final_point mem
  have general (r : GPR) (nr : r ≠ .rax) (nc : r ≠ .rcx) (n8 : r ≠ .r8) :
      mid.regs.get r = s.regs.get r := by
    have inspected := inspect_effect s i live counter
      (scalarRead _ ⟨0,by change 0 < 8; decide,by simp⟩).1
      (scalarRead _ ⟨7,by change 7 < 8; decide,rfl⟩).1
    exact ((mask_effect _ inspected.live).2.2.2.2.2 r nr n8).trans (inspected.keeps r nr nc)
  refine ⟨path.append walk,⟨?_,done.live,done.stack.trans prepared.stack,?_,?_,?_⟩⟩
  · change (selectPrefix mid 18).rip = _
    rw [done.pc,midPC]
    simp only [show ¬18 < 18 by decide, if_false]
    bv_omega
  · intro r na nc nd n8
    exact (prefix_preserves mid bit prepared.live midPC prepared.cursor prepared.mask
      target midCode authority midRights 18 (by decide) r nc nd n8).trans (general r na nc n8)
  · simpa only [show mid.regs.get .rsp = s.regs.get .rsp from prepared.stack,
      show mid.regs.get .rbp = s.regs.get .rbp from prepared.point,
      show mid.mem = s.mem from prepared.memory, bit] using val
  · intro p away
    change (byteView (selectPrefix mid 18).mem).cells p = _
    rw [mem,prepared.stack]
    have outside := caller_outside_delta _ dstValid p away
    exact (writeWords_outside _ _ _ _ _ outside).trans (by rw [prepared.memory])

#print axioms prepared_selector
end Crypto.BlsG1Mul.Standard.X86_64.ADX
