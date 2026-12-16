import Proofs.KzgExtendedCells.RISCVIteration

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000

namespace Crypto.Kzg.ExtendedCells.RISCV64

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

open Crypto.ARM64.Imported (allPerm_true_iff)
theorem Invocation.wrapper_exec {base : Addr} {s : CPU} (c : Invocation base s) : CodeGrants riscvInstructions base s := by
  refine ⟨c.wrapperAlign, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp c.wrapperExec i (by change i < byteLength riscvInstructions + 2; omega)

theorem Invocation.wrapper_fetch {base : Addr} {s : CPU} (c : Invocation base s)
    (off count : Nat) (fits : off + count ≤ byteLength riscvInstructions) :
    CallAccess (scope base s) (memoryEvent (.fetch (base + BitVec.ofNat 64 off) count)) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  rintro p ⟨j, inside, rfl⟩
  change j < count at inside
  change (scope base s).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact .inl (.inl (caller_region_contains_offset _ c.codeValid _ (by
    change off + j < byteLength riscvInstructions + 2
    omega)))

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


def rootsEntry (base : Addr) (u : CPU) := {(rootsReady base u).put 1#5 (base + 76#64) with pc := rootsBase base}
def rootsTrace (base : Addr) : List (List Access) := [[.fetch (base + 60#64) 2], [.fetch (base + 62#64) 2], [.fetch (base + 64#64) 4], [.fetch (base + 68#64) 4], [.fetch (base + 72#64) 4]]

theorem roots_trace (pc : u.pc = base + 60#64) : observations rootsFragment u = rootsTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem roots_effect (pc : u.pc = base + 60#64) :
    Crypto.X25519.Invert.RISCV64.execute rootsFragment u = rootsEntry base u := by
  rw [lifted_execute,roots_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,prepare_roots_effect base u pc]
  have site : (rootsReady base u).pc = base + 72#64 := by
    change u.pc + 12#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(rootsReady base u).put 1#5 ((rootsReady base u).pc + 4#64) with pc := (rootsReady base u).pc + BitVec.ofInt 64 (riscvRootsDelta - 72)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem roots_path (c : Invocation base s) (pc : u.pc = base + 60#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (rootsTrace base) (rootsEntry base u) ∧
    ∀ e ∈ rootsTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← roots_trace pc,← roots_effect pc]
    exact fragment_replay (r := ()) (roots_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [rootsTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 60 2 (by decide +kernel)
    · exact c.wrapper_fetch 62 2 (by decide +kernel)
    · exact c.wrapper_fetch 64 4 (by decide +kernel)
    · exact c.wrapper_fetch 68 4 (by decide +kernel)
    · exact c.wrapper_fetch 72 4 (by decide +kernel)

def fftEntry (base : Addr) (u : CPU) := {(fftReady base u).put 1#5 (base + 100#64) with pc := fftBase base}
def fftTrace (base : Addr) : List (List Access) := [[.fetch (base + 76#64) 2], [.fetch (base + 78#64) 4], [.fetch (base + 82#64) 4], [.fetch (base + 86#64) 2], [.fetch (base + 88#64) 4], [.fetch (base + 92#64) 4], [.fetch (base + 96#64) 4]]

theorem fft_trace (pc : u.pc = base + 76#64) : observations fftFragment u = fftTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 4], [Access.fetch (u.pc + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 2], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 2#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem fft_effect (pc : u.pc = base + 76#64) :
    Crypto.X25519.Invert.RISCV64.execute fftFragment u = fftEntry base u := by
  rw [lifted_execute,fft_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,prepare_fft_effect base u pc]
  have site : (fftReady base u).pc = base + 96#64 := by
    change u.pc + 20#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(fftReady base u).put 1#5 ((fftReady base u).pc + 4#64) with pc := (fftReady base u).pc + BitVec.ofInt 64 (riscvFftDelta - 96)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem fft_path (c : Invocation base s) (pc : u.pc = base + 76#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (fftTrace base) (fftEntry base u) ∧
    ∀ e ∈ fftTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← fft_trace pc,← fft_effect pc]
    exact fragment_replay (r := ()) (fft_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [fftTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 76 2 (by decide +kernel)
    · exact c.wrapper_fetch 78 4 (by decide +kernel)
    · exact c.wrapper_fetch 82 4 (by decide +kernel)
    · exact c.wrapper_fetch 86 2 (by decide +kernel)
    · exact c.wrapper_fetch 88 4 (by decide +kernel)
    · exact c.wrapper_fetch 92 4 (by decide +kernel)
    · exact c.wrapper_fetch 96 4 (by decide +kernel)

def reversalEntry (base : Addr) (u : CPU) := {(reversalReady base u).put 1#5 (base + 122#64) with pc := reversalBase base}
def reversalTrace (base : Addr) : List (List Access) := [[.fetch (base + 100#64) 2], [.fetch (base + 102#64) 4], [.fetch (base + 106#64) 4], [.fetch (base + 110#64) 4], [.fetch (base + 114#64) 4], [.fetch (base + 118#64) 4]]

theorem reversal_trace (pc : u.pc = base + 100#64) : observations reversalFragment u = reversalTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 4], [Access.fetch (u.pc + 2#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 4#64) 4], [Access.fetch (u.pc + 2#64 + 4#64 + 4#64 + 4#64 + 4#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem reversal_effect (pc : u.pc = base + 100#64) :
    Crypto.X25519.Invert.RISCV64.execute reversalFragment u = reversalEntry base u := by
  rw [lifted_execute,reversal_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,prepare_reversal_effect base u pc]
  have site : (reversalReady base u).pc = base + 118#64 := by
    change u.pc + 18#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(reversalReady base u).put 1#5 ((reversalReady base u).pc + 4#64) with pc := (reversalReady base u).pc + BitVec.ofInt 64 (riscvReversalDelta - 118)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem reversal_path (c : Invocation base s) (pc : u.pc = base + 100#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (reversalTrace base) (reversalEntry base u) ∧
    ∀ e ∈ reversalTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← reversal_trace pc,← reversal_effect pc]
    exact fragment_replay (r := ()) (reversal_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [reversalTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 100 2 (by decide +kernel)
    · exact c.wrapper_fetch 102 4 (by decide +kernel)
    · exact c.wrapper_fetch 106 4 (by decide +kernel)
    · exact c.wrapper_fetch 110 4 (by decide +kernel)
    · exact c.wrapper_fetch 114 4 (by decide +kernel)
    · exact c.wrapper_fetch 118 4 (by decide +kernel)

def encodeEntry (base : Addr) (u : CPU) := {(encodeReady u).put 1#5 (base + 132#64) with pc := encodeBase base}
def encodeTrace (base : Addr) : List (List Access) := [[.fetch (base + 124#64) 2], [.fetch (base + 126#64) 2], [.fetch (base + 128#64) 4]]

theorem encode_trace (pc : u.pc = base + 124#64) : observations encodeFragment u = encodeTrace base := by
  change [[Access.fetch (u.pc) 2], [Access.fetch (u.pc + 2#64) 2], [Access.fetch (u.pc + 2#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc]
  rfl

theorem encode_effect (pc : u.pc = base + 124#64) :
    Crypto.X25519.Invert.RISCV64.execute encodeFragment u = encodeEntry base u := by
  rw [lifted_execute,encode_lift,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append,prepare_encode_effect u]
  have site : (encodeReady u).pc = base + 128#64 := by
    change u.pc + 4#64 = _
    simp only [pc,BitVec.add_assoc] <;> rfl
  change {(encodeReady u).put 1#5 ((encodeReady u).pc + 4#64) with pc := (encodeReady u).pc + BitVec.ofInt 64 (riscvEncodeDelta - 128)} = _
  rw [site,BitVec.add_assoc,BitVec.add_assoc]
  rfl

theorem encode_path (c : Invocation base s) (pc : u.pc = base + 124#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (encodeTrace base) (encodeEntry base u) ∧
    ∀ e ∈ encodeTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    rw [← encode_trace pc,← encode_effect pc]
    exact fragment_replay (r := ()) (encode_checked base) pc loaded code ⟨rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [encodeTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 124 2 (by decide +kernel)
    · exact c.wrapper_fetch 126 2 (by decide +kernel)
    · exact c.wrapper_fetch 128 4 (by decide +kernel)

end Crypto.Kzg.ExtendedCells.RISCV64
