import Proofs.KzgExtendedCells.RISCVAfter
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


set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
def initOut (s : CPU) := (s.put 20#5 8192).advance 2
abbrev nextOut := advanced
def initTrace (base : Addr) : List (List Access) := [[.fetch (base + 122#64) 2]]

theorem init_trace (pc : u.pc = base + 122#64) : observations initFragment u = initTrace base := by
  change [[Access.fetch (u.pc) 2]] = _
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem init_path (c : Invocation base s) (pc : u.pc = base + 122#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (initTrace base) (initOut u) ∧
    ∀ e ∈ initTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    have eff : Crypto.X25519.Invert.RISCV64.execute initFragment u = initOut u := by
      rw [lifted_execute,init_lift,init_effect];rfl
    rw [← init_trace pc,← eff]
    exact fragment_replay (r := ()) (init_checked base) pc loaded code ⟨rfl, trivial⟩
  · intro e h b hb
    simp only [initTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 122 2 (by decide +kernel)
def nextTrace (base : Addr) : List (List Access) := [[.fetch (base + 132#64) 4], [.fetch (base + 136#64) 4], [.fetch (base + 140#64) 2], [.fetch (base + 142#64) 4]]

theorem next_trace (pc : u.pc = base + 132#64) : observations nextFragment u = nextTrace base := by
  change [[Access.fetch (u.pc) 4], [Access.fetch (u.pc + 4#64) 4], [Access.fetch (u.pc + 4#64 + 4#64) 2], [Access.fetch (u.pc + 4#64 + 4#64 + 2#64) 4]] = _
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem next_path (c : Invocation base s) (pc : u.pc = base + 132#64)
    (fixed : ∀ p, fixedRegion base s p → u.mem.cells p = s.mem.cells p) :
    Replay (images base) u (nextTrace base) (nextOut u) ∧
    ∀ e ∈ nextTrace base, ∀ b ∈ e, CallAccess (scope base s) (memoryEvent b) := by
  constructor
  · obtain ⟨loaded,code⟩ := c.reload (u := u) fixed
    have eff : Crypto.X25519.Invert.RISCV64.execute nextFragment u = nextOut u := by
      rw [lifted_execute,next_lift,next_effect]
    rw [← next_trace pc,← eff]
    exact fragment_replay (r := ()) (next_checked base) pc loaded code ⟨rfl, rfl, rfl, rfl, trivial⟩
  · intro e h b hb
    simp only [nextTrace,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> obtain rfl := List.mem_singleton.mp hb
    · exact c.wrapper_fetch 132 4 (by decide +kernel)
    · exact c.wrapper_fetch 136 4 (by decide +kernel)
    · exact c.wrapper_fetch 140 2 (by decide +kernel)
    · exact c.wrapper_fetch 142 4 (by decide +kernel)

end Crypto.Kzg.ExtendedCells.RISCV64
