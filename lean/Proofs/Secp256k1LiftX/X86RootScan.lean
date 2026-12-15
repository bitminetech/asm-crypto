import Proofs.Secp256k1LiftX.X86Block

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (words_value_injective)
open Crypto.P256.PointLoad.X86_64 (errorStatus scanWord xorCoordinate join slotWords assign assignLogic loadState xorState joinState load_step xor_step join_step)
open Crypto.Secp256k1.ModPow.X86_64 (checked_access)
open Crypto.Poly1305.X86_64 (execute_append)
open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataPermitted dataEvents dataEvents_append data_grants_of_events localAccesses)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)


def finishReads (p : Val) : List DataAccess :=
  [96, 104, 112, 120, 32, 40, 48, 56].map (fun off => ⟨false, p + off, 8⟩)

private theorem load_access (s : Cpu) (r : GPR) (off : Val) :
    localAccesses s (scanWord r off) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [scanWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

private theorem xor_access (s : Cpu) (r : GPR) (off : Val) (len : Nat) :
    localAccesses s (xorCoordinate r off len) = some [⟨false, s.regs.get .rsp + off, 8⟩] := by
  simp [xorCoordinate, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset]

theorem finish_observations (s : Cpu) (live : s.ms = none) :
    dataEvents (compareOutput ++ [compareResult]) s = some (finishReads (s.regs.get .rsp)) := by
  have pure (t : Cpu) (d r : GPR) : localAccesses t (join d r) = some [] := rfl
  have statusAccess (t : Cpu) : localAccesses t errorStatus = some [] := rfl
  have branchAccess (t : Cpu) : localAccesses t compareResult = some [] := rfl
  simp (config := {decide := true}) [compareOutput, finishReads, dataEvents, load_access, xor_access, pure, statusAccess, branchAccess,
    load_step, xor_step, join_step, loadState, xorState, joinState, assign, assignLogic, Regs.get_set_ne, live]


theorem Invocation.local_read {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {p : BitVec 64}
    (stack : p = (localsArea s).base) (off : Nat) (fits : off + 8 ≤ 192) :
    DataPermitted a ⟨false,p + BitVec.ofNat 64 off,8⟩ := by
  have addr : p + BitVec.ofNat 64 off = (stackBuffer s).base + BitVec.ofNat 64 (216 + off) := by
    rw [stack,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  rw [addr]
  exact checked_access false c.stackRead.extent c.stackRead.read _ _ (by change 216 + off + 8 ≤ 464; omega)

theorem Invocation.local_write {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {p : BitVec 64}
    (stack : p = (localsArea s).base) (off : Nat) (fits : off + 8 ≤ 192) :
    DataPermitted a ⟨true,p + BitVec.ofNat 64 off,8⟩ := by
  have addr : p + BitVec.ofNat 64 off = (stackBuffer s).base + BitVec.ofNat 64 (216 + off) := by
    rw [stack,BitVec.ofNat_add,← BitVec.add_assoc]; rfl
  rw [addr]
  exact checked_access true c.stackWrite.extent c.stackWrite.write _ _ (by change 216 + off + 8 ≤ 464; omega)

theorem Invocation.scan_grants {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace} (path : LinkedReplay (family base) a s trace u)
    (regs : Registers base s u) :
    Crypto.Poly1305.X86_64.DataGrants a (compareOutput ++ [compareResult]) u := by
  apply data_grants_of_events (finish_observations u regs.live)
  intro event member
  obtain ⟨off,inside,rfl⟩ := List.mem_map.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c.local_read regs.stack 96 (by decide)
  · exact c.local_read regs.stack 104 (by decide)
  · exact c.local_read regs.stack 112 (by decide)
  · exact c.local_read regs.stack 120 (by decide)
  · exact c.local_read regs.stack 32 (by decide)
  · exact c.local_read regs.stack 40 (by decide)
  · exact c.local_read regs.stack 48 (by decide)
  · exact c.local_read regs.stack 56 (by decide)

def rootTrace (u : Cpu) := parentTrace (compareOutput ++ [compareResult]) u
def rootCheck (u : Cpu) := execute (compareOutput ++ [compareResult]) u
def validRoot (s : Cpu) := square (yMont (keyX s)) = rhsMont (keyX s)

theorem Invocation.check_root {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace}
    (path : LinkedReplay (family base) a s trace u)
    (e : Engine base s u (throughRoot (keyX s)))
    (site : u.rip = base + BitVec.ofNat 64 (linkOffset 5)) :
    let v := rootCheck u
    LinkedReplay (family base) a u (rootTrace u) v ∧
      Engine base s v (throughRoot (keyX s)) ∧ v.regs.get .rax = 5#64 ∧
      (validRoot s → v.rip = base + 331#64) ∧ (¬validRoot s → v.rip = base + 563#64) := by
  have sq := (e.holds .temporary (square (yMont (keyX s))) rfl).1
  have rhs := (e.holds .rightSide (rhsMont (keyX s)) rfl).1
  let v := execute compareOutput u
  have scan : OutputScan u v := scan_effect u e.regs.live
  have test : v.flags.zf = true ↔ validRoot s := by
    rw [scan.accepts,← words_value_injective.eq_iff]
    have lhs : slotWords u 96 = (work s).words (byteView u.mem) .temporary := by
      unfold slotWords
      rw [e.regs.stack]
      simp only [byteView_read64]
      rfl
    have right : slotWords u 32 = (work s).words (byteView u.mem) .rightSide := by
      unfold slotWords
      rw [e.regs.stack]
      simp only [byteView_read64]
      rfl
    rw [lhs,right,sq,rhs]; rfl
  have canon : canonical (v.rip + 238#64) = true := by
    rw [scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    exact c.canonical_site 563 (by decide +kernel)
  have branch : rootCheck u = v.setRip (v.rip + if v.flags.zf then 6#64 else 238#64) := by
    rw [rootCheck,execute_append]
    exact status_branch v scan.running canon
  have live : (rootCheck u).ms = none := by rw [branch]; exact scan.running
  refine ⟨c.block path comparison_image.1 site (c.scan_grants path e.regs) live,?_,?_,?_,?_⟩
  · have mem : (rootCheck u).mem = u.mem := by
      rw [branch]
      exact scan.memory
    refine ⟨?_, by rw [mem]; exact e.frame, by rw [mem]; exact e.holds⟩
    rw [branch]
    constructor
    · exact scan.stack.trans e.regs.stack
    · exact scan.input.trans e.regs.input
    · exact scan.output.trans e.regs.output
    · exact scan.pool.trans e.regs.pool
    · exact scan.tag.trans e.regs.tag
    · exact scan.running
  · rw [branch]; exact scan.status
  · intro ok
    rw [branch]
    change v.rip + _ = _
    rw [if_pos (test.mpr ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · intro ok
    rw [branch]
    change v.rip + _ = _
    rw [if_neg (mt test.mp ok),scan.pc,site,BitVec.add_assoc,BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.LiftX.X86_64
