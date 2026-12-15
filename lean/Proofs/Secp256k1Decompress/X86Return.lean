import Proofs.Secp256k1Decompress.X86Restore

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.X86_64.Linked (LinkedReplay)

open Crypto.HMACSHA256.X86_64 (returnSlots)
open Crypto.Poly1305.X86_64 (data_grants_of_events DataPermitted popData return_observations)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)

open Crypto.Poly1305.X86_64 (dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Crypto.X86_64 (Event)

def checkPath : List Instr → Bool
  | [] => true
  | i :: rest => ordinary i && (wrapperShape i.op).isSome &&
      (rest.isEmpty || Crypto.X86_64.linear i) && checkPath rest

private theorem operand_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, size⟩ := i
  obtain ⟨⟨shape, form⟩, _⟩ := Option.isSome_iff_exists.mp supported
  change op = shape.op at form
  subst op
  cases shape <;> rfl

private theorem supported_operands {i : Instr} (supported : (wrapperShape i.op).isSome = true) :
    Crypto.X86_64.ScalarLeaf i := by
  obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp supported
  exact ⟨shape.val, shape.property⟩

private theorem data_defined {ops : List Instr} (checked : checkPath ops = true) (s : Cpu) :
    ∃ data, dataEvents ops s = some data := by
  induction ops generalizing s with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    obtain ⟨here, now⟩ := Crypto.X86_64.scalar_accesses_defined i s (supported_operands supported)
    obtain ⟨there, next⟩ := ih checked.2 (step i s)
    exact ⟨here ++ there, by rw [dataEvents, operand_access supported, now, next]; rfl⟩

theorem parent_public {ops : List Instr} {s t : Cpu} (checked : checkPath ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (data : dataEvents ops s = dataEvents ops t) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing s t with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    have form := supported_operands supported
    obtain ⟨left, seenS⟩ := Crypto.X86_64.scalar_accesses_defined i s form
    obtain ⟨right, seenT⟩ := Crypto.X86_64.scalar_accesses_defined i t form
    have shapeS := Crypto.X86_64.dataAccesses_forms i s form
    have shapeT := Crypto.X86_64.dataAccesses_forms i t form
    have length : left.length = right.length := by
      rw [seenS] at shapeS
      rw [seenT] at shapeT
      cases casesShape : Crypto.X86_64.accessForms i <;> simp_all
    obtain ⟨backS, tailS⟩ := data_defined checked.2 (step i s)
    obtain ⟨backT, tailT⟩ := data_defined checked.2 (step i t)
    have flattened : left ++ backS = right ++ backT := by
      simpa only [dataEvents, operand_access supported, seenS, seenT, tailS, tailT,
        Option.bind_some, Option.map_some, Option.some.injEq] using data
    obtain ⟨head, after⟩ := List.append_inj flattened length
    have here : (s.rip, i, (observes s i).getD []) =
        (t.rip, i, (observes t i).getD []) := by
      rw [ordinary_access _ _ checked.1.1.1, ordinary_access _ _ checked.1.1.1, operand_access supported, operand_access supported, seenS, seenT, pc, head]
    cases rest with
    | nil => exact congrArg (· :: []) here
    | cons j rest =>
      have beforeS := execute_live_before _ s liveS
      have beforeT := execute_live_before _ t liveT
      have afterS := execute_live_before (j :: rest) (step i s) liveS
      have afterT := execute_live_before (j :: rest) (step i t) liveT
      have straight : Crypto.X86_64.linear i = true := by simpa using checked.1.2
      have next : (step i s).rip = (step i t).rip := by
        rw [Crypto.X86_64.linear_pc form beforeS afterS straight, Crypto.X86_64.linear_pc form beforeT afterT straight, pc]
      exact congrArg₂ List.cons here (ih checked.2 next liveS liveT (by rw [tailS, tailT, after]))

theorem epilogue_checked : checkFragment 193 leave = true := by decide +kernel

theorem Invocation.exit_grants {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s)
    {u : Cpu} (d : Result base s u) : Crypto.Poly1305.X86_64.DataGrants a leave u := by
  apply data_grants_of_events (return_observations u 168#64 7 d.live)
  let offsets : List Nat := [640,648,656,664,672,680]
  have slots : popData returnSlots (u.regs.get .rsp + 168#64) =
      offsets.map (fun off => ⟨false,(stackBuffer s).base + BitVec.ofNat 64 off,8⟩) ++
        [⟨false,(returnBuffer s).base,8⟩] := by
    rw [d.stack,local_base]
    simp [offsets,returnSlots,popData,Crypto.Poly1305.X86_64.readWord,stackBuffer,returnBuffer,
      stackRegion,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.reduceAdd]
  rw [slots]
  intro event member
  rcases List.mem_append.mp member with localArea | link
  · obtain ⟨offset,found,rfl⟩ := List.mem_map.mp localArea
    have each : ∀ off ∈ offsets, off + 8 ≤ 688 := by decide +kernel
    exact checked_access false c.stackRead.extent c.stackRead.read offset 8 (each offset found)
  · obtain rfl := List.mem_singleton.mp link
    simpa using checked_access (a := a) false c.returns.extent c.returns.read 0 8 (by decide : 8 ≤ 8)

def leaveTrace (u : Cpu) := parentTrace leave u

theorem Invocation.exit_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (d : Result base s u) :
    LinkedReplay (family base) a u (leaveTrace u) (execute leave u) ∧ Returned s u (execute leave u) := by
  have ret := c.restore d
  exact ⟨c.block path epilogue_checked (by decide +kernel) d.next (c.exit_grants d) ret.live,ret⟩

theorem leave_public {base : BitVec 64} {a b : Authority} {s t : Cpu} {u v : Cpu} {p q}
    (left : Invocation base a s) (right : Invocation base b t) (same : SamePublic s t)
    (runA : LinkedReplay (family base) a s p u) (runB : LinkedReplay (family base) b t q v)
    (x : Result base s u) (y : Result base t v) :
    leaveTrace u = leaveTrace v := by
  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have pc := x.next.trans y.next.symm
  apply parent_public (ops := leave) (by decide +kernel) pc (left.restore x).live (right.restore y).live
  unfold leave
  rw [return_observations _ _ _ x.live,return_observations _ _ _ y.live,stack]

end Crypto.Secp256k1.Decompress.X86_64
