import Proofs.BlsG1Add.X86FillMemory
import Proofs.BlsG1Add.X86ProbePlan

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5700000

namespace Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (DataGrants data_grants_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add.ARM64 (storeWords storeWords_append stores_outside infinityWord)

def poolReady (s : Cpu) := step poolAddress s
def copyReady (s : Cpu) := execute (fillXY 6) (poolReady s)
def zeroSetup : List Instr := [⟨.lea .q .rcx (fromReg .r13 96#64),4⟩,clearEax]
def zeroReady (s : Cpu) := execute zeroSetup (copyReady s)
def clearedZ (s : Cpu) := execute (fillZ 6) (zeroReady s)
def cursorSetup : List Instr := [clearEdi,setImmediate .r14 18#64 6]
def materialized (s : Cpu) := execute materialize s

theorem zero_setup (s : Cpu) (live : s.ms = none) :
    execute zeroSetup s = {s with
      regs := (s.regs.set .rcx (s.regs.get .r13+96#64)).set .rax 0#64
      rip := s.rip+6#64
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  change step clearEax (step ⟨.lea .q .rcx (fromReg .r13 96#64),4⟩ s) = _
  rw [lea_reg _ _ _ _ _ live,clearEax,clear_register _ _ (by exact live)]
  simp [BitVec.add_assoc]

theorem cursor_setup (s : Cpu) (live : s.ms = none) :
    execute cursorSetup s = {s with
      regs := (s.regs.set .rdi 0#64).set .r14 18#64
      rip := s.rip+8#64
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor+1}} := by
  change step (setImmediate .r14 18#64 6) (step clearEdi s) = _
  rw [clearEdi,clear_register _ _ live,set_immediate _ _ _ _ (by exact live)]
  simp [BitVec.add_assoc,show Value.trunc .d 18#64 = 18#64 from rfl]

theorem pool_target {base : Val} {s : Cpu} (pc : s.rip = Image.selector.address base+417#64)
    (live : s.ms = none) : (poolReady s).regs.get .rcx = (oneRegion base).base := by
  rw [poolReady,pool_address _ live,Regs.get_set_same,pc]
  simp only [Image.address,x86SelectDelta,oneRegion,poolRegion,slice]
  bv_omega

theorem infinity_slice (l : Layout) : pointRegion l.work = slice (workRegion l) 0 144 := by
  simp [pointRegion,slice,workRegion]

theorem infinity_valid {base : Val} (c : Invocation base) : (pointRegion (layout c.cpu).work).Valid := by
  rw [infinity_slice]
  exact slice_valid _ _ _ (layout_valid c).work (by change 144 ≤ 720; decide) (by decide)

theorem infinity_inside {base : Val} (c : Invocation base) (p : Val) :
    (pointRegion (layout c.cpu).work).Contains p → (stackRegion c.cpu).Contains p := by
  rw [infinity_slice]
  intro hit
  apply work_inside c p
  exact slice_inside _ _ _ (layout_valid c).work (by change 144 ≤ 720; decide) (by decide) _ hit

theorem fill_rights {base : Val} (c : Invocation base) :
    FillRights c.authority (oneRegion base).base (layout c.cpu).work := by
  have pool : (oneRegion base).Valid := slice_valid _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide)
  refine ⟨pool,infinity_valid c,?_,?_,?_⟩
  · intro p hit
    exact c.stackPool p ⟨infinity_inside c p hit.1,slice_inside _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide) _ hit.2⟩
  · intro i j len
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have byte := caller_region_contains_offset (oneRegion base) pool (8*i.val+j) (by change _ < 48; have := i.isLt; omega)
    exact c.readPool _ (slice_inside _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide) _ byte)
  · intro i j len
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have byte := caller_region_contains_offset (pointRegion (layout c.cpu).work) (infinity_valid c) (8*i.val+j)
      (by change _ < 144; have := i.isLt; omega)
    exact c.writeStack _ (infinity_inside c _ byte)

structure Materialized {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = Image.selector.address base+551#64
  stable : ∀ r : GPR, r ≠ .rcx → r ≠ .rax → r ≠ .rdi → r ≠ .r14 → t.regs.get r = s.regs.get r
  index : t.regs.get .rdi = 0#64
  count : t.regs.get .r14 = 18#64
  live : t.ms = none
  memory : byteView t.mem =
    storeWords (layout c.cpu).work (byteView s.mem)
      (xyWrites (fun i => (byteView s.mem).read64 ((oneRegion base).base+BitVec.ofNat 64 (8*i))) 6 ++ zWrites 6)

theorem Materialized.frame {base : Val} {c : Invocation base} {s t : Cpu} (done : Materialized c s t)
    (p : Val) (away : ¬(pointRegion (layout c.cpu).work).Contains p) : t.mem.read p = s.mem.read p := by
  rw [← byteView_read t.mem p,← byteView_read s.mem p]
  apply read8_of_cell
  rw [done.memory]
  exact stores_outside (infinity_valid c) _ _ _ away

theorem materialize_path {base : Val} (c : Invocation base) {s : Cpu} (placed : Placed base s)
    (pc : s.rip = Image.selector.address base+417#64) (live : s.ms = none)
    (work : s.regs.get .r13 = (layout c.cpu).work) :
    LinkedReplay (family base) c.authority s (wrapperEvents materialize s) (materialized s) ∧
      Materialized c s (materialized s) := by
  let a := poolReady s
  let b := copyReady s
  let d := zeroReady s
  let e := clearedZ s
  have init := pool_address s live
  have al : a.ms = none := by change (step poolAddress s).ms = none; rw [init]; exact live
  have aWork : a.regs.get .r13 = (layout c.cpu).work := by
    change (step poolAddress s).regs.get .r13 = _
    rw [init,Regs.get_set_ne _ _ _ _ (by decide),work]
  have aPool := pool_target pc live
  have rights := fill_rights c
  have data : FillRights c.authority (a.regs.get .rcx) (a.regs.get .r13) := by
    rw [aPool,aWork]
    exact rights
  obtain ⟨xy,xyData⟩ := fill_xy a c.authority al data 6 (by decide)
  change XYFacts a b 6 at xy
  have beforeZ : d = {b with
      regs := (b.regs.set .rcx (b.regs.get .r13+96#64)).set .rax 0#64
      rip := b.rip+6#64
      flags := Flags.logic .d 0 (b.oracle.bits b.oracle.cursor) b.flags
      oracle := {b.oracle with cursor := b.oracle.cursor+1}} := zero_setup b xy.live
  have dl : d.ms = none := by rw [beforeZ]; exact xy.live
  have dz : d.regs.get .rax = 0#64 := by rw [beforeZ,Regs.get_set_same]
  have dc : d.regs.get .rcx = (layout c.cpu).work+96#64 := by
    rw [beforeZ,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same,xy.stable _ (by decide),aWork]
  obtain ⟨z,zData⟩ := fill_z d c.authority (layout c.cpu).work dl dz dc rights.write 6 (by decide)
  change ZFacts d e (layout c.cpu).work 6 at z
  have finish : materialized s = execute cursorSetup e := by
    dsimp only [materialized,e,clearedZ,zeroReady,copyReady,poolReady]
    change execute ([poolAddress] ++ fillXY 6 ++ zeroSetup ++ fillZ 6 ++ cursorSetup) s = _
    simp only [execute_append]
    rfl
  have state := finish.trans (cursor_setup e z.live)
  have result : Materialized c s (materialized s) := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · rw [state,z.pc]
      change d.rip+BitVec.ofNat 64 (7*6)+8#64 = _
      rw [beforeZ,xy.pc]
      change a.rip+BitVec.ofNat 64 (12*6-(if (6 : Nat) = 0 then 0 else 1))+6#64+42#64+8#64 = _
      change (step poolAddress s).rip + _ + _ + _ + _ = _
      rw [init,pc]
      simp only [BitVec.add_assoc]
      rfl
    · intro r rcx rax rdi r14
      rw [state,Regs.get_set_ne _ _ _ _ (Ne.symm r14),Regs.get_set_ne _ _ _ _ (Ne.symm rdi),
        z.stable r rcx,beforeZ,Regs.get_set_ne _ _ _ _ (Ne.symm rax),Regs.get_set_ne _ _ _ _ (Ne.symm rcx),xy.stable r rax]
      change (step poolAddress s).regs.get r = _
      rw [init,Regs.get_set_ne _ _ _ _ (Ne.symm rcx)]
    · rw [state,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_same]
    · rw [state,Regs.get_set_same]
    · rw [state]
      exact z.live
    · rw [state,z.memory,beforeZ,xy.memory,aWork,← storeWords_append]
      change storeWords _ (byteView a.mem) _ = _
      have amem : a.mem = s.mem := by change (step poolAddress s).mem = s.mem; rw [init]
      have sameValue : copyValue a = fun i =>
          (byteView s.mem).read64 ((oneRegion base).base+BitVec.ofNat 64 (8*i)) := by
        funext i
        change (byteView a.mem).read64 (a.regs.get .rcx+BitVec.ofNat 64 (8*i)) = _
        rw [show a.regs.get .rcx = _ from aPool,amem]
      rw [amem,sameValue]
  have accesses : DataGrants c.authority materialize s := by
    change DataGrants c.authority ([poolAddress] ++ fillXY 6 ++ zeroSetup ++ fillZ 6 ++ cursorSetup) s
    simp only [data_grants_append,execute_append]
    exact ⟨⟨⟨⟨⟨⟨[],rfl,by simp⟩,trivial⟩,xyData⟩,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩,
      zData⟩,⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩⟩
  obtain ⟨events,path,_,rfl⟩ := selector_replay materialize_code pc (placed.images .selector)
    (c.codeRights .selector) accesses result.live
  exact ⟨path,result⟩

end Crypto.BlsG1Add.X86_64
