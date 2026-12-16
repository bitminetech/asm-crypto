import Proofs.KzgCosetFft.RISCVSail

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace Crypto.Kzg.CosetFft.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access BorrowAgreement MemorySchedule memoryEvent reg_put)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Baseline (BorrowScope CallAccess Region)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (nearCall near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants observations)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.Keccak256 (byteLength)


variable {base : Addr} {s u : CPU}

theorem Invocation.reload (c : Invocation base s)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Loaded (images base) u.mem ∧ CodeGrants riscvInstructions base u := by
  have code : Loaded (images base) u.mem := by
    constructor
    · rintro ⟨⟩ j fits
      change UInt8.ofBitVec (u.mem.read8 (base + BitVec.ofNat 64 j)) = _
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      exact (congrArg UInt8.ofBitVec (read8_of_cell _ (fixed _ fixedHeld))).trans
        (c.parent_loaded.bytes () j fits)
    · rintro ⟨⟩ j fits
      have fixedHeld : fixedRegion base s (base + BitVec.ofNat 64 j) := .inl
        (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions at fits; change j < byteLength riscvInstructions + 2; omega))
      have eq := fixed _ fixedHeld
      change (((u.mem.perm (base + BitVec.ofNat 64 j)).w && !(u.mem.perm (base + BitVec.ofNat 64 j)).x) = false)
      simp only [Arm64.Memory.perm, eq]
      exact c.parent_loaded.readOnly () j fits
  have executable : CodeGrants riscvInstructions base u := by
    refine ⟨c.wrapperAlign, ?_⟩
    apply (canExec_cells_eq _ _ _ _ (fun j fits => fixed _ (.inl
      (caller_region_contains_offset _ c.codeValid j (by change j < byteLength riscvInstructions + 2; omega))))).trans
    exact c.wrapper_exec.executable
  exact ⟨code,executable⟩

def forwardEntry (base : Addr) (u : CPU) := {(firstShiftReady base u).put 1#5 (base + 56#64) with pc := shiftBase base}
def forwardTrace (base : Addr) : List (List Access) := [[.fetch (base + 44#64) 4], [.fetch (base + 48#64) 4], [.fetch (base + 52#64) 4]]

theorem forward_trace (pc : u.pc = base + 44#64) : observations forwardFragment u = forwardTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 4], [Access.fetch (u.pc + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem forward_effect (pc : u.pc = base + 44#64) :
    Crypto.X25519.Invert.RISCV64.execute forwardFragment u = forwardEntry base u := by
  rw [lifted_execute,forward_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,firstShift_effect base u pc]
  have site : (firstShiftReady base u).pc = base + 52#64 := by
    change u.pc + 8#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(firstShiftReady base u).put 1#5 ((firstShiftReady base u).pc + 4#64) with pc := (firstShiftReady base u).pc + BitVec.ofInt 64 (riscvShiftDelta - 52)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem forward_path (c : Invocation base s) (pc : u.pc = base + 44#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (forwardTrace base) (forwardEntry base u) ∧
    ∀ e ∈ forwardTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← forward_trace pc,← forward_effect pc]
    exact fragment_replay (r := ()) (forward_checked base) pc loaded code ⟨rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [forwardTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 44 4 (by decide +kernel)
    · exact c.wrapper_fetch 48 4 (by decide +kernel)
    · exact c.wrapper_fetch 52 4 (by decide +kernel)

def transformEntry (base : Addr) (u : CPU) := {(secondFftReady base u).put 1#5 (base + 68#64) with pc := fftBase base}
def transformTrace (base : Addr) : List (List Access) := [[.fetch (base + 56#64) 2], [.fetch (base + 58#64) 2], [.fetch (base + 60#64) 2], [.fetch (base + 62#64) 2], [.fetch (base + 64#64) 4]]

theorem transform_trace (pc : u.pc = base + 56#64) : observations transformFragment u = transformTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64 + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem transform_effect (pc : u.pc = base + 56#64) :
    Crypto.X25519.Invert.RISCV64.execute transformFragment u = transformEntry base u := by
  rw [lifted_execute,transform_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,secondFft_effect base u pc]
  have site : (secondFftReady base u).pc = base + 64#64 := by
    change u.pc + 8#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(secondFftReady base u).put 1#5 ((secondFftReady base u).pc + 4#64) with pc := (secondFftReady base u).pc + BitVec.ofInt 64 (riscvFftDelta - 64)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem transform_path (c : Invocation base s) (pc : u.pc = base + 56#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (transformTrace base) (transformEntry base u) ∧
    ∀ e ∈ transformTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← transform_trace pc,← transform_effect pc]
    exact fragment_replay (r := ()) (transform_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [transformTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 56 2 (by decide +kernel)
    · exact c.wrapper_fetch 58 2 (by decide +kernel)
    · exact c.wrapper_fetch 60 2 (by decide +kernel)
    · exact c.wrapper_fetch 62 2 (by decide +kernel)
    · exact c.wrapper_fetch 64 4 (by decide +kernel)

def inverseEntry (base : Addr) (u : CPU) := {u.put 1#5 (base + 74#64) with pc := fftBase base}
def inverseTrace (base : Addr) : List (List Access) := [[.fetch (base + 70#64) 4]]

theorem inverse_trace (pc : u.pc = base + 70#64) : observations inverseFragment u = inverseTrace base := by
  change [[Access.fetch (u.pc) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem inverse_effect (pc : u.pc = base + 70#64) :
    Crypto.X25519.Invert.RISCV64.execute inverseFragment u = inverseEntry base u := by
  rw [lifted_execute,inverse_lift]
  have site : u.pc = base + 70#64 := by
    change u.pc = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {u.put 1#5 (u.pc + 4#64) with pc := u.pc + BitVec.ofInt 64 (riscvFftDelta - 70)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem inverse_path (c : Invocation base s) (pc : u.pc = base + 70#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (inverseTrace base) (inverseEntry base u) ∧
    ∀ e ∈ inverseTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← inverse_trace pc,← inverse_effect pc]
    exact fragment_replay (r := ()) (inverse_checked base) pc loaded code ⟨rfl, trivial⟩
  · intro e h b hb
    simp only [inverseTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 70 4 (by decide +kernel)

def scaleEntry (base : Addr) (u : CPU) := {(secondShiftReady base u).put 1#5 (base + 90#64) with pc := shiftBase base}
def scaleTrace (base : Addr) : List (List Access) := [[.fetch (base + 74#64) 2], [.fetch (base + 76#64) 2], [.fetch (base + 78#64) 4], [.fetch (base + 82#64) 4], [.fetch (base + 86#64) 4]]

theorem scale_trace (pc : u.pc = base + 74#64) : observations scaleFragment u = scaleTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem scale_effect (pc : u.pc = base + 74#64) :
    Crypto.X25519.Invert.RISCV64.execute scaleFragment u = scaleEntry base u := by
  rw [lifted_execute,scale_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,secondShift_effect base u pc]
  have site : (secondShiftReady base u).pc = base + 86#64 := by
    change u.pc + 12#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(secondShiftReady base u).put 1#5 ((secondShiftReady base u).pc + 4#64) with pc := (secondShiftReady base u).pc + BitVec.ofInt 64 (riscvShiftDelta - 86)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem scale_path (c : Invocation base s) (pc : u.pc = base + 74#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (scaleTrace base) (scaleEntry base u) ∧
    ∀ e ∈ scaleTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← scale_trace pc,← scale_effect pc]
    exact fragment_replay (r := ()) (scale_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [scaleTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 74 2 (by decide +kernel)
    · exact c.wrapper_fetch 76 2 (by decide +kernel)
    · exact c.wrapper_fetch 78 4 (by decide +kernel)
    · exact c.wrapper_fetch 82 4 (by decide +kernel)
    · exact c.wrapper_fetch 86 4 (by decide +kernel)

def jumpEntry (base : Addr) (u : CPU) := {u with pc := base + 90#64}
def jumpTrace (base : Addr) : List (List Access) := [[.fetch (base + 68#64) 2]]

theorem jump_trace (pc : u.pc = base + 68#64) : observations jumpFragment u = jumpTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem jump_effect (pc : u.pc = base + 68#64) :
    Crypto.X25519.Invert.RISCV64.execute jumpFragment u = jumpEntry base u := by
  rw [lifted_execute,jump_lift]
  change {u with pc := u.pc + 22#64} = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem jump_path (c : Invocation base s) (pc : u.pc = base + 68#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (jumpTrace base) (jumpEntry base u) ∧
    ∀ e ∈ jumpTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← jump_trace pc,← jump_effect pc]
    exact fragment_replay (r := ()) (jump_checked base) pc loaded code ⟨rfl, trivial⟩
  · intro e h b hb
    simp only [jumpTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 68 2 (by decide +kernel)

end Crypto.Kzg.CosetFft.RISCV64
