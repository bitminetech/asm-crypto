import Proofs.BlsG2Add.ARMPlanRun
import Proofs.BlsG2Add.ARMIdentity
import Proofs.BlsG2Add.Representation

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame preservesRegisters RegisterFrame)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (Pair)

def keepPointers (r : Nat) : Bool := (19 ≤ r && r ≤ 21)

private theorem pointers_kept {l : Layout} {s t : State} (known : Pointers l s)
    (frame : RegisterFrame keepPointers s t) (stack : t.sp = s.sp) : Pointers l t :=
  ⟨(frame.regs 19#5 (by decide)).trans known.first,(frame.regs 20#5 (by decide)).trans known.second,
    (frame.regs 21#5 (by decide)).trans known.dst,stack.trans known.work⟩

private theorem context_readonly {base : Word} {initial s t : State}
    (prior : Context base initial s) (same : t.mem = s.mem) : Context base initial t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [same]
  exacts [prior.perms,prior.readable,prior.modulus,prior.inverse,prior.squared,prior.squareModulus,prior.squareInv]

def compareCode : List Instr := comparison 192 288 .x22 ++ comparison 384 480 .x23

def identityCode : List Instr := identity .x19 .x24 ++ identity .x20 .x25

structure ProjectionMasks (s : State) (x y : Bool) : Prop where
  x : s.readReg64 .x22 = mask x
  y : s.readReg64 .x23 = mask y

structure IdentityMasks (s : State) (first second : Bool) : Prop where
  first : s.readReg64 .x24 = mask first
  second : s.readReg64 .x25 = mask second

theorem compare_path {base : Word} (c : Invocation base) {s : State}
    (arrive : AtWrapper base c.cpu s 164) :
    let t := runDecoded compareCode s
    ∃ events, Replay (Image.wrapper.program base) s compareCode events t ∧
      LinkedExecution base s events t ∧ AtWrapper base c.cpu t 492 ∧ t.mem = s.mem ∧
      ProjectionMasks t
        (pairEqual (temporaryValue (layout c.cpu) s.mem 2) (temporaryValue (layout c.cpu) s.mem 3))
        (pairEqual (temporaryValue (layout c.cpu) s.mem 4) (temporaryValue (layout c.cpu) s.mem 5)) := by
  let a := runDecoded (comparison 192 288 .x22) s
  let t := runDecoded (comparison 384 480 .x23) a
  have first (i : Fin 12) : s.mem.canRead (leftAddress s 192+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    unfold leftAddress
    rw [arrive.pointers.work]
    exact read_operand c arrive.context (.temporary 2) i
  have second (i : Fin 12) : s.mem.canRead (rightAddress s 288+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    unfold rightAddress
    rw [arrive.pointers.work]
    exact read_operand c arrive.context (.temporary 3) i
  obtain ⟨maskA,memA,spA,liveA,pcA⟩ := compare_mask s 192 288 .x22 (by simp) first second
  have third (i : Fin 12) : a.mem.canRead (leftAddress a 384+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    unfold leftAddress
    rw [memA,spA,arrive.pointers.work]
    exact read_operand c arrive.context (.temporary 4) i
  have fourth (i : Fin 12) : a.mem.canRead (rightAddress a 480+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    unfold rightAddress
    rw [memA,spA,arrive.pointers.work]
    exact read_operand c arrive.context (.temporary 5) i
  obtain ⟨maskB,memB,spB,liveB,pcB⟩ := compare_mask a 384 480 .x23 (by simp) third fourth
  have same : runDecoded compareCode s = t := by simp only [compareCode,run_append,a,t]
  dsimp only
  rw [same]
  have canonicalMaskX : t.readReg64 .x22 = mask (pairEqual
      (temporaryValue (layout c.cpu) s.mem 2) (temporaryValue (layout c.cpu) s.mem 3)) := by
    rw [(decoded_register_frame (fun r => r == 22) _ a (by decide +kernel)).regs 22#5 (by decide),maskA]
    unfold leftAddress rightAddress
    rw [arrive.pointers.work]
    rfl
  have canonicalMaskY : t.readReg64 .x23 = mask (pairEqual
      (temporaryValue (layout c.cpu) s.mem 4) (temporaryValue (layout c.cpu) s.mem 5)) := by
    rw [maskB]
    unfold leftAddress rightAddress
    rw [memA,spA,arrive.pointers.work]
    rfl
  have live := liveB.trans (liveA.trans arrive.live)
  have checked := selector_replay_sites.1
  obtain ⟨trace,used⟩ := fragment_replay checked arrive.pc (arrive.code .wrapper) (same ▸ live)
  change Replay (Image.wrapper.program base) s compareCode trace (runDecoded compareCode s) at used
  rw [same] at used
  have path := replay_linked (routine := .wrapper) used (checkStraightLine_permitted checked)
  have memory := memB.trans memA
  have location : t.pc = base+BitVec.ofNat 64 492 := by
    rw [pcB,pcA,arrive.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have regs := decoded_register_frame keepPointers compareCode s (by decide +kernel)
  rw [same] at regs
  exact ⟨trace,used,path,⟨pointers_kept arrive.pointers regs (spB.trans spA),location,live,
    LinkedExecution.keeps_code path arrive.code,context_readonly arrive.context memory⟩,memory,
    ⟨canonicalMaskX,canonicalMaskY⟩⟩

theorem identity_path {base : Word} (c : Invocation base) {s : State}
    (arrive : AtWrapper base c.cpu s 828) :
    let t := runDecoded identityCode s
    ∃ events, Replay (Image.wrapper.program base) s identityCode events t ∧
      LinkedExecution base s events t ∧ AtWrapper base c.cpu t 1004 ∧ t.mem = s.mem ∧
      IdentityMasks t (pairZero (inputValue (layout c.cpu) s.mem false 2))
        (pairZero (inputValue (layout c.cpu) s.mem true 2)) ∧
      t.readReg64 .x22 = s.readReg64 .x22 ∧ t.readReg64 .x23 = s.readReg64 .x23 := by
  let a := runDecoded (identity .x19 .x24) s
  let t := runDecoded (identity .x20 .x25) a
  have rA : ZeroReads s false := by
    intro i
    unfold identityOperand
    simp only [Bool.false_eq_true,if_false,arrive.pointers.first]
    exact read_operand c arrive.context (.first 2) i
  obtain ⟨maskA,memA,spA,liveA,pcA⟩ := identity_mask s false .x24 (by simp) rA
  change a.mem = s.mem at memA
  have aSecond : a.readReg64 .x20 = (layout c.cpu).second :=
    ((decoded_register_frame keepPointers _ s (by decide +kernel)).regs 20#5 (by decide)).trans arrive.pointers.second
  have rB : ZeroReads a true := by
    intro i
    unfold identityOperand
    simp only [if_true,aSecond,memA]
    exact read_operand c arrive.context (.second 2) i
  obtain ⟨maskB,memB,spB,liveB,pcB⟩ := identity_mask a true .x25 (by simp) rB
  have same : runDecoded identityCode s = t := by simp only [identityCode,run_append,a,t]
  dsimp only
  rw [same]
  have maskFirst : t.readReg64 .x24 = mask (pairZero (inputValue (layout c.cpu) s.mem false 2)) := by
    rw [(decoded_register_frame (fun r => r == 24) _ a (by decide +kernel)).regs 24#5 (by decide)]
    change a.readReg64 .x24 = _
    change a.readReg64 .x24 = _ at maskA
    rw [maskA]
    simp only [identityOperand,Bool.false_eq_true,if_false,arrive.pointers.first]
    rfl
  have maskSecond : t.readReg64 .x25 = mask (pairZero (inputValue (layout c.cpu) s.mem true 2)) := by
    change t.readReg64 .x25 = _ at maskB
    rw [maskB]
    simp only [identityOperand,if_true,aSecond,memA]
    rfl
  have live := liveB.trans (liveA.trans arrive.live)
  have checked := selector_replay_sites.2.1
  obtain ⟨trace,used⟩ := fragment_replay checked arrive.pc (arrive.code .wrapper) (same ▸ live)
  change Replay (Image.wrapper.program base) s identityCode trace (runDecoded identityCode s) at used
  rw [same] at used
  have path := replay_linked (routine := .wrapper) used (checkStraightLine_permitted checked)
  have memory := memB.trans memA
  have location : t.pc = base+BitVec.ofNat 64 1004 := by
    change t.pc = _ at pcB
    change a.pc = _ at pcA
    rw [pcB,pcA,arrive.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have regs := decoded_register_frame keepPointers identityCode s (by decide +kernel)
  rw [same] at regs
  have masks := decoded_register_frame (fun r => r == 22 || r == 23) identityCode s (by decide +kernel)
  rw [same] at masks
  exact ⟨trace,used,path,⟨pointers_kept arrive.pointers regs (spB.trans spA),location,live,
    LinkedExecution.keeps_code path arrive.code,context_readonly arrive.context memory⟩,memory,
    ⟨maskFirst,maskSecond⟩,masks.regs 22#5 (by decide),masks.regs 23#5 (by decide)⟩

end Crypto.BlsG2Add.ARM64
