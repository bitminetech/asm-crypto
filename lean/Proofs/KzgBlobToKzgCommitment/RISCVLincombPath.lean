import Proofs.KzgBlobToKzgCommitment.RISCVEdges
import Proofs.KzgBlobToKzgCommitment.RISCVArguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation rom base s size}

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem Idle.grant_length (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).length.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.length_valid
    (fun p hit => h.write p (.inr (.inl (ready.length_inside p hit)))) 0 8 (by change 0 + 8 ≤ 8;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

theorem Idle.grant_arena (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).arena.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.arena_valid
    (fun p hit => h.write p (.inr (.inl (ready.arena_inside p hit)))) 0 8 (by change 0 + 8 ≤ 168232;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op scalar move)
@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl



theorem before7 (u : CPU) :
    (execute (lincombFragment.take 7) u).reg 14#5 = u.reg 21#5 + 131216#64 ∧
    (execute (lincombFragment.take 7) u).mem = u.mem := by
  let pre := prepareLincomb.take 7
  have eq : (lincombFragment.take 7).map Op.core = pre := by decide +kernel
  rw [lifted_execute,eq]
  constructor
  all_goals simp (config := {decide := true}) [pre,runCode,prepareLincomb,allocate,headers,arguments,headerMem,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_zero,BitVec.add_assoc]
  all_goals rfl


theorem before12 (u : CPU) :
    (execute (lincombFragment.take 12) u).reg 14#5 = u.reg 21#5 + 131216#64 ∧
    (execute (lincombFragment.take 12) u).mem = u.mem.write64 (u.reg 21#5 + 131216#64) 4096#64 := by
  let pre := prepareLincomb.take 12
  have eq : (lincombFragment.take 12).map Op.core = pre := by decide +kernel
  rw [lifted_execute,eq]
  constructor
  all_goals simp (config := {decide := true}) [pre,runCode,prepareLincomb,allocate,headers,arguments,headerMem,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_zero,BitVec.add_assoc]
  all_goals rfl


def lincombTrace (base count work : Addr) : Trace :=
  [ [Access.fetch (base + 70#64) 4],
    [Access.fetch (base + 74#64) 4],
    [Access.fetch (base + 78#64) 2],
    [Access.fetch (base + 80#64) 2],
    [Access.fetch (base + 82#64) 2],
    [Access.fetch (base + 84#64) 2],
    [Access.fetch (base + 86#64) 4],
    [Access.fetch (base + 90#64) 2,Access.write count .double],
    [Access.fetch (base + 92#64) 2],
    [Access.fetch (base + 94#64) 4],
    [Access.fetch (base + 98#64) 2],
    [Access.fetch (base + 100#64) 2],
    [Access.fetch (base + 102#64) 4,Access.write work .double],
    [Access.fetch (base + 106#64) 2],
    [Access.fetch (base + 108#64) 2],
    [Access.fetch (base + 110#64) 2],
    [Access.fetch (base + 112#64) 2],
    [Access.fetch (base + 114#64) 4],
    [Access.fetch (base + 118#64) 2],
    [Access.fetch (base + 120#64) 4]]

theorem lincomb_trace (pc : u.pc = base + 70#64) :
    observations lincombFragment u = lincombTrace base (u.reg 21#5 + 131216#64) (u.reg 21#5 + 131224#64) := by
  change [ [Access.fetch (u.pc) 4],
    [Access.fetch (u.pc + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64) 2,Access.write ((execute (lincombFragment.take 7) u).reg 14#5 + 0#64) .double],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64) 4,Access.write ((execute (lincombFragment.take 12) u).reg 14#5 + 8#64) .double],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 4#64 + 2#64 + 2#64 + 2#64 + 2#64 + 4#64 + 2#64) 4]] = _
  rw [(before7 u).1,(before12 u).1]
  simp only [pc,BitVec.add_assoc,BitVec.add_zero]
  rfl

theorem lincomb_path (h : Idle c u) (pc : u.pc = base + 70#64)
    (ready : (buffers s size).Ready) (poly : u.reg 21#5 = (buffers s size).poly.base) :
    Replay (images base) u (lincombTrace base (buffers s size).length.base (buffers s size).arena.base)
      (runCode (prepareLincomb ++ [lincombCall]) u) ∧
    Allowed rom base s size (lincombTrace base (buffers s size).length.base (buffers s size).arena.base) := by
  have lengthPtr : u.reg 21#5 + 131216#64 = (buffers s size).length.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.length,regionSlice,BitVec.add_assoc]
    rfl
  have arenaPtr : u.reg 21#5 + 131224#64 = (buffers s size).arena.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.arena,regionSlice,BitVec.add_assoc]
    rfl
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.toIntact.code
    have steps : execute lincombFragment u = runCode (prepareLincomb ++ [lincombCall]) u := by
      rw [lifted_execute,lincomb_lift]
    rw [← lengthPtr,← arenaPtr,← lincomb_trace pc,← steps]
    apply fragment_replay (r := ()) (lincomb_checked base) pc loaded rights
    have first (z : CPU) (ok : (Access.write (z.reg 14#5 + 0#64) .double).permitted z.mem = true) :
        Crypto.X25519.Invert.RISCV64.DataGrants ((lincombFragment.take 12).drop 7) z := by
      refine ⟨?_,rfl,rfl,rfl,rfl,trivial⟩
      change ((Access.write (z.reg 14#5 + 0#64) .double).permitted z.mem && true) = true
      rw [ok];rfl
    have last (z : CPU) (ok : (Access.write (z.reg 14#5 + 8#64) .double).permitted z.mem = true) :
        Crypto.X25519.Invert.RISCV64.DataGrants (lincombFragment.drop 12) z := by
      refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
      change ((Access.write (z.reg 14#5 + 8#64) .double).permitted z.mem && true) = true
      rw [ok];rfl
    rw [← List.take_append_drop 12 lincombFragment, Crypto.X25519.Invert.RISCV64.dataGrants_append]
    constructor
    · rw [← List.take_append_drop 7 (lincombFragment.take 12),Crypto.X25519.Invert.RISCV64.dataGrants_append]
      refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
      rw [List.take_take,show min 7 12 = 7 by decide]
      apply first
      simp only [(before7 u).1,(before7 u).2,BitVec.add_zero,lengthPtr,Access.permitted,
        Crypto.RISCV64.Width.bytes,ready.length_aligned,beq_self_eq_true,Bool.true_and,h.grant_length ready]
    · apply last
      rw [(before12 u).1,(before12 u).2,BitVec.add_assoc,show 131216#64 + 8#64 = 131224#64 by rfl]
      simp only [arenaPtr,Access.permitted,Crypto.RISCV64.Width.bytes,ready.arena_aligned,
        beq_self_eq_true,Bool.true_and,Crypto.ARM64.Imported.canWrite_write64,h.grant_arena ready]
  · intro e mem b hb
    simp only [lincombTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    · subst b; exact c.wrapper_fetch 70 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 74 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 78 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 80 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 82 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 84 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 86 4 (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact c.wrapper_fetch 90 2 (by decide +kernel)
      · refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
        rintro p ⟨j,hj,rfl⟩
        exact .inr (.inl (ready.length_inside _
          (caller_region_contains_offset _ ready.length_valid j hj)))
    · subst b; exact c.wrapper_fetch 92 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 94 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 98 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 100 2 (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact c.wrapper_fetch 102 4 (by decide +kernel)
      · refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
        rintro p ⟨j,hj,rfl⟩
        exact .inr (.inl (ready.arena_inside _
          (caller_region_contains_offset _ ready.arena_valid j (Nat.lt_trans (show j < 8 from hj) (by change 8 < 168232; decide)))))
    · subst b; exact c.wrapper_fetch 106 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 108 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 110 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 112 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 114 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 118 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 120 4 (by decide +kernel)

#print axioms lincomb_path
end Crypto.Kzg.BlobToKzgCommitment.RISCV64
