import Proofs.KzgComputeChallenge.RISCVHashArgs
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 3800

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open Crypto.RISCV64 (Access memoryEvent)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations execute)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode)
variable {base : Addr} {s u : CPU} {size : Nat} {c : Invocation rom base s size}

open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem Idle.grant (h : Idle c u) (ready : (buffers s size).Ready) :
    u.mem.canWrite (buffers s size).transcript.base 8 = true := by
  have grant := caller_region_write u.mem _ ready.transcript_valid
    (fun p hit => h.write p (.inr (.inl (ready.transcript_inside p hit)))) 0 8 (by change 0 + 8 ≤ 131240;decide)
  simpa only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] using grant

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op scalar move)

theorem before_work (u : CPU) : (execute (hashFragment.take 10) u).reg 12#5 = u.reg 21#5 + 131248#64 := by
  let pre := prepareHash.take 10
  have eq : (hashFragment.take 10).map Op.core = pre := by decide +kernel
  rw [lifted_execute,eq]
  simp (config := {decide := true}) [pre,prepareHash,high,runCode,Op.step,scalar,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,BitVec.add_assoc]
  all_goals rfl

theorem before_mem (u : CPU) : (execute (hashFragment.take 10) u).mem = u.mem := by
  let pre := prepareHash.take 10
  have eq : (hashFragment.take 10).map Op.core = pre := by decide +kernel
  rw [lifted_execute,eq]
  simp (config := {decide := true}) [pre,prepareHash,high,runCode,Op.step,scalar,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.move,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,BitVec.add_assoc]
  all_goals rfl

def hashTrace (base addr : Addr) : Trace :=
  [ [Access.fetch (base + 86#64) 4],
    [Access.fetch (base + 90#64) 4],
    [Access.fetch (base + 94#64) 4],
    [Access.fetch (base + 98#64) 2],
    [Access.fetch (base + 100#64) 2],
    [Access.fetch (base + 102#64) 4],
    [Access.fetch (base + 106#64) 4],
    [Access.fetch (base + 110#64) 4],
    [Access.fetch (base + 114#64) 4],
    [Access.fetch (base + 118#64) 4],
    [Access.fetch (base + 122#64) 4,Access.write addr .double],
    [Access.fetch (base + 126#64) 4]]

theorem hash_trace (pc : u.pc = base + 86#64) :
    observations hashFragment u = hashTrace base (u.reg 21#5 + 131248#64) := by
  let before := execute (hashFragment.take 10) u
  have work := before_work u
  change [ [Access.fetch (u.pc) 4],
    [Access.fetch (u.pc + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64) 2],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64 + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64 + 4#64) 4],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) 4,Access.write (before.reg 12#5 + 0#64) .double],
    [Access.fetch (u.pc + 4#64 + 4#64 + 4#64 + 2#64 + 2#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64) 4]] = _
  rw [show before.reg 12#5 = _ from work]
  simp only [pc,BitVec.add_assoc,BitVec.add_zero]
  rfl

theorem hash_path (h : Idle c u) (pc : u.pc = base + 86#64)
    (ready : (buffers s size).Ready) (poly : u.reg 21#5 = (buffers s size).poly.base) :
    Replay (images base) u (hashTrace base (buffers s size).transcript.base) (runCode (prepareHash ++ [hashCall]) u) ∧
    Allowed rom base s size (hashTrace base (buffers s size).transcript.base) := by
  have dest : u.reg 21#5 + 131248#64 = (buffers s size).transcript.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.transcript,regionSlice,BitVec.add_assoc]
    rfl
  have grant : (Access.write (u.reg 21#5 + 131248#64 + 0#64) .double).permitted u.mem = true := by
    simp only [BitVec.add_zero,dest,Access.permitted,Crypto.RISCV64.Width.bytes,ready.transcript_aligned,
      beq_self_eq_true,Bool.true_and,h.grant ready]
  constructor
  · obtain ⟨loaded,rights⟩ := c.reload (u := u) h.toIntact.code
    have steps : execute hashFragment u = runCode (prepareHash ++ [hashCall]) u := by rw [lifted_execute,hash_lift]
    rw [← dest,← hash_trace pc,← steps]
    apply fragment_replay (r := ()) (hash_checked base) pc loaded rights
    rw [← List.take_append_drop 10 hashFragment, Crypto.X25519.Invert.RISCV64.dataGrants_append]
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
    have rest (z : CPU) (ok : (Access.write (z.reg 12#5 + 0#64) .double).permitted z.mem = true) :
        Crypto.X25519.Invert.RISCV64.DataGrants (hashFragment.drop 10) z := by
      refine ⟨?_,rfl,trivial⟩
      change ((Access.write (z.reg 12#5 + 0#64) .double).permitted z.mem && true) = true
      rw [ok];rfl
    apply rest
    rw [before_work,before_mem]
    exact grant
  · intro e mem b hb
    simp only [hashTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    · subst b; exact c.wrapper_fetch 86 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 90 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 94 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 98 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 100 2 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 102 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 106 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 110 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 114 4 (by decide +kernel)
    · subst b; exact c.wrapper_fetch 118 4 (by decide +kernel)
    · rcases hb with rfl | rfl
      · exact c.wrapper_fetch 122 4 (by decide +kernel)
      · refine ⟨fun _ h => h.elim,?_,fun _ h => h.elim,fun _ h => h.elim⟩
        rintro p ⟨j,hj,rfl⟩
        exact .inr (.inl (ready.transcript_inside _
          (caller_region_contains_offset _ ready.transcript_valid j (Nat.lt_trans (show j < 8 from hj) (by change 8 < 131240; decide)))))
    · subst b; exact c.wrapper_fetch 126 4 (by decide +kernel)

end Crypto.Kzg.ComputeChallenge.RISCV64
