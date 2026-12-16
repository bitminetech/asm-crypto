import Proofs.KzgInterpolate.RISCVSuffix
import Proofs.KzgInterpolate.RISCVPrefixPair
import Proofs.KzgInterpolate.Finish

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent reg_put)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (near_call_reg)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Keccak256 (byteLength)


set_option maxHeartbeats 900000
set_option maxRecDepth 6000

structure Transition {base : Addr} {s : CPU} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) (m : Machine) (mid : CPU) (events : List (List Access)) (actual : Machine) (out : CPU) : Prop where
  ran : SailWrapper env.schedule tick m mid events actual out
  alive : StateAgrees actual out
  system : SystemRegistersAgree m actual
  cells : ∀ p, (scope base s).protected p → out.mem.cells p = mid.mem.cells p
  fixed : ∀ r ∈ ([3#5,4#5] : List Reg), out.reg r = mid.reg r
  accesses : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base s) (memoryEvent a)

variable {base : Addr} {s reversed : CPU} (c : Invocation base s) (env : Environment base s)
    (tick : Nat) {m : Machine}
    (fixed : ∀ p, staticRegion base s p → reversed.mem.cells p = s.mem.cells p)
    (board : ScalarBoard m) (alive : StateAgrees m reversed)

def invertTrace (base : Addr) := [[Access.fetch (base + 94#64) 2],
   [Access.fetch (base + 96#64) 2],
   [Access.fetch (base + 98#64) 2],
   [Access.fetch (base + 100#64) 4],
   [Access.fetch (base + 104#64) 4]]

include fixed board alive in
theorem Invocation.invert_transition (pc : reversed.pc = base + 94#64) :
    ∃ actual out, Transition c env tick m reversed (invertTrace base) actual out ∧
      out.pc = invertBase base ∧ out.reg 1#5 = base + 108#64 ∧
      out.reg 2#5 = reversed.reg 2#5 ∧
      out.reg 10#5 = reversed.reg 19#5 ∧
      out.reg 11#5 = reversed.reg 18#5 + 2048#64 ∧
      out.reg 9#5 = reversed.reg 9#5 ∧
      out.reg 18#5 = reversed.reg 18#5 := by
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      reversed.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    fixed _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have loaded : Loaded (images base) reversed.mem := by
    constructor
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (after j (by omega)))).trans (c.parent_loaded.bytes () j fit)
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      have cells := after j (by omega)
      change (((reversed.mem.perm (base + BitVec.ofNat 64 j)).w && !(reversed.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, cells]
      exact c.parent_loaded.readOnly () j fit
  have executable : CodeGrants riscvInstructions base reversed := by
    refine ⟨c.wrapperAlign, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => fixed _ (.inl
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable

  have rights : DataGrants invertFragment reversed := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  have path : Replay (images base) reversed (observations invertFragment reversed) (invertEntry base reversed) := by
    rw [invertEntry, ← invert_fragment_exec base reversed pc]
    exact fragment_replay (r := ()) (invert_checked base) pc loaded executable rights
  have trace : observations invertFragment reversed = invertTrace base := by
    change [[Access.fetch (reversed.pc) 2],
      [Access.fetch (reversed.pc + 2#64) 2],
      [Access.fetch (reversed.pc + 2#64 + 2#64) 2],
      [Access.fetch (reversed.pc + 2#64 + 2#64 + 2#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 2#64 + 2#64 + 4#64) 4]] = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have fetchScope (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
      CallAccess (scope base s) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
    refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
    rintro p ⟨j, inside, rfl⟩
    change j < count at inside
    change (scope base s).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapper_held (off + j) (by omega)
  have access : ∀ e ∈ Crypto.X25519.Invert.RISCV64.observations invertFragment reversed, ∀ a ∈ e,
      CallAccess (scope base s) (memoryEvent a) := by
    rw [trace,invertTrace]
    intro e hit a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 94 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 96 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 98 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 100 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 104 4 (by decide +kernel)
  obtain ⟨out, ran, agreement⟩ := path.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside; omega))
  have placed : ChunkCodePlacement riscvInstructions base reversed.mem :=
    ⟨env.parentPlacement.window, (canExec_cells_eq _ _ _ _ after).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨actual, positive, agreed, stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access
    board alive
  obtain ⟨edge,link,mem⟩ := invert_entry_edge pc
  have reg (i : Reg) : out.reg i = (invertEntry base reversed).reg i := by
    unfold CPU.reg
    rw [agreement.registers]
  have cells (p : Addr) (held : (scope base s).protected p) : out.mem.cells p = reversed.mem.cells p := by
    have eq := agreement.memory p held
    rw [mem] at eq
    exact eq.symm
  have keeps (r : Reg) (other : r ≠ 1#5) :
      out.reg r = (invertReady base reversed).reg r := by
    rw [reg,invertEntry,invertCall,near_call_reg,reg_put,if_neg other]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · rfl
  rw [← trace]
  refine ⟨actual,out,⟨positive,agreed,stable,cells,?_,access⟩,agreement.pc.symm.trans edge,
    (reg _).trans link,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> rw [keeps _ (by decide)] <;>
      simp (config := {decide := true}) only [invertReady,Crypto.RISCV64.reg_advance,reg_put,if_pos,if_neg]
  all_goals
    rw [keeps _ (by decide)]
    simp (config := {decide := true}) only [invertReady,Crypto.RISCV64.reg_advance,reg_put,if_pos,if_neg]

def shiftTrace (base : Addr) := [[Access.fetch (base + 108#64) 2],
   [Access.fetch (base + 110#64) 4],
   [Access.fetch (base + 114#64) 4],
   [Access.fetch (base + 118#64) 2],
   [Access.fetch (base + 120#64) 2],
   [Access.fetch (base + 122#64) 4],
   [Access.fetch (base + 126#64) 4]]

include fixed board alive in
theorem Invocation.shift_transition (pc : reversed.pc = base + 108#64) :
    ∃ actual out, Transition c env tick m reversed (shiftTrace base) actual out ∧
      out.pc = shiftBase base ∧ out.reg 1#5 = base + 130#64 ∧
      out.reg 2#5 = reversed.reg 2#5 ∧
      out.reg 10#5 = reversed.reg 9#5 ∧
      out.reg 11#5 = inputAddress base riscvReversalOrderDelta ∧
      out.reg 12#5 = reversed.reg 18#5 + 2048#64 := by
  have after (j : Nat) (fit : j < byteLength riscvInstructions + 2) :
      reversed.mem.cells (base + BitVec.ofNat 64 j) = s.mem.cells (base + BitVec.ofNat 64 j) :=
    fixed _ (.inl (caller_region_contains_offset _ c.codeValid j fit))
  have loaded : Loaded (images base) reversed.mem := by
    constructor
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (after j (by omega)))).trans (c.parent_loaded.bytes () j fit)
    · rintro ⟨⟩ j fit
      change j < byteLength riscvInstructions at fit
      have cells := after j (by omega)
      change (((reversed.mem.perm (base + BitVec.ofNat 64 j)).w && !(reversed.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, cells]
      exact c.parent_loaded.readOnly () j fit
  have executable : CodeGrants riscvInstructions base reversed := by
    refine ⟨c.wrapperAlign, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => fixed _ (.inl
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable

  have rights : DataGrants shiftFragment reversed := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have path : Replay (images base) reversed (observations shiftFragment reversed) (shiftEntry base reversed) := by
    rw [shiftEntry, ← shift_fragment_exec base reversed pc]
    exact fragment_replay (r := ()) (shift_checked base) pc loaded executable rights
  have trace : observations shiftFragment reversed = shiftTrace base := by
    change [[Access.fetch (reversed.pc) 2],
      [Access.fetch (reversed.pc + 2#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64) 2],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64) 2],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64 + 2#64) 4],
      [Access.fetch (reversed.pc + 2#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64) 4]] = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have fetchScope (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
      CallAccess (scope base s) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
    refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
    rintro p ⟨j, inside, rfl⟩
    change j < count at inside
    change (scope base s).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact c.wrapper_held (off + j) (by omega)
  have access : ∀ e ∈ Crypto.X25519.Invert.RISCV64.observations shiftFragment reversed, ∀ a ∈ e,
      CallAccess (scope base s) (memoryEvent a) := by
    rw [trace,shiftTrace]
    intro e hit a present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 108 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 110 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 114 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 118 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 120 2 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 122 4 (by decide +kernel)
    · obtain rfl := List.mem_singleton.mp present
      exact fetchScope 126 4 (by decide +kernel)
  obtain ⟨out, ran, agreement⟩ := path.scheduled env.schedule tick (BorrowAgreement.refl _ _)
    (fun event seen a member => within_scope (access event seen a member))
    (fun r j inside => c.wrapper_held j (by cases r; change j < byteLength riscvInstructions at inside; omega))
  have placed : ChunkCodePlacement riscvInstructions base reversed.mem :=
    ⟨env.parentPlacement.window, (canExec_cells_eq _ _ _ _ after).trans env.parentPlacement.executable,
      env.parentPlacement.packed⟩
  obtain ⟨actual, positive, agreed, stable⟩ := scheduled_wrapper_sail ran loaded placed c.wrapper_held env.ram access
    board alive
  obtain ⟨edge,link,mem⟩ := shift_entry_edge pc
  have reg (i : Reg) : out.reg i = (shiftEntry base reversed).reg i := by
    unfold CPU.reg
    rw [agreement.registers]
  have cells (p : Addr) (held : (scope base s).protected p) : out.mem.cells p = reversed.mem.cells p := by
    have eq := agreement.memory p held
    rw [mem] at eq
    exact eq.symm
  have keeps (r : Reg) (other : r ≠ 1#5) :
      out.reg r = (shiftReady base reversed).reg r := by
    rw [reg,shiftEntry,shiftCall,near_call_reg,reg_put,if_neg other]
    split
    · rename_i zero
      subst r
      exact (Crypto.RISCV64.reg_zero _).symm
    · rfl
  rw [← trace]
  refine ⟨actual,out,⟨positive,agreed,stable,cells,?_,access⟩,agreement.pc.symm.trans edge,
    (reg _).trans link,?_ ,?_ ,?_ ,?_ ⟩
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl <;> rw [keeps _ (by decide)] <;>
      simp (config := {decide := true}) only [shiftReady,Crypto.RISCV64.reg_advance,reg_put,if_pos,if_neg]
  all_goals
    rw [keeps _ (by decide)]
    simp (config := {decide := true}) only [shiftReady,Crypto.RISCV64.reg_advance,reg_put,if_pos,if_neg]

end Crypto.Kzg.Interpolate.RISCV64
