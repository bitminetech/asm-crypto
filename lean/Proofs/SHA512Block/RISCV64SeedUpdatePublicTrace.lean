import Proofs.SHA512Block.RISCV64SeedCopyPublicTrace

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (execute PublicFlow publicPath public_path)
open Crypto.Ed25519.PublicKey.RISCV64
  (BorrowedSailTrace borrowedSegment_observed borrowedSegment_matchedPublic borrowedSegment_matchedPublic_count observePolyCode observePolyCode_length observePoly_eq observeAppend)

private def initialPrefix := seedUpdateInitial.dropLast
private def initialRegisters : List Reg := [0, 2, 10, 11]
private def setupRegisters : List Reg := [0, 2, 8, 9, 18]
private def setupOutputs := (publicPath seedUpdateCopySetup setupRegisters).getD []

private theorem updateInitial_observed {s t : CPU} (same : PublicFlow initialRegisters s t) :
    observePolyCode seedUpdateInitial s = observePolyCode seedUpdateInitial t := by
  have shape : seedUpdateInitial = initialPrefix ++ [scalar (.branch .eq 19 0 70#64) 4] := by decide +kernel
  have checked : (publicPath initialPrefix initialRegisters).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  obtain ⟨events, state⟩ := public_path flow same
  have earlier := (observePoly_eq initialPrefix s).trans (events.trans (observePoly_eq initialPrefix t).symm)
  have later (u : CPU) : observePolyCode [scalar (.branch .eq 19 0 70#64) 4] u = [[Access.fetch u.pc 4]] := rfl
  rw [shape, observeAppend, observeAppend, earlier, later, later, state.pc]

private theorem noBlocks_observed {s t : CPU} (pc : s.pc = t.pc) :
    observePolyCode seedUpdateCheckBlocks s = observePolyCode seedUpdateCheckBlocks t := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 2]] = [[Access.fetch t.pc 4], [.fetch (t.pc + 4#64) 2]]
  rw [pc]

structure SeedUpdatePublicInput (s : CPU) : Prop where
  empty : s.mem.read64 (s.reg 10#5 + 64#64) = 0#64
  size : s.mem.read64 (s.reg 11#5 + 16#64) = 32#64

set_option maxRecDepth 8192 in
private theorem beforeCopyPublic {s t : CPU} (same : PublicFlow initialRegisters s t)
    (is : SeedUpdatePublicInput s) (it : SeedUpdatePublicInput t)
    (data : seedUpdateInput s = seedUpdateInput t) :
    (seedUpdateBeforeBlocks s).pc = (seedUpdateBeforeBlocks t).pc ∧
      PublicFlow setupRegisters (seedUpdateBeforeCopySetup s) (seedUpdateBeforeCopySetup t) := by
  have firstS := initial_view s is.empty is.size
  have firstT := initial_view t it.empty it.size
  have nextS := noBlock_view (seedUpdateBeforeBlocks s) firstS.1
  have nextT := noBlock_view (seedUpdateBeforeBlocks t) firstT.1
  have pc := firstS.2.2.2.2.1.trans ((congrArg (· + 98#64) same.pc).trans firstT.2.2.2.2.1.symm)
  refine ⟨pc, ⟨nextS.2.2.2.2.1.trans ((congrArg (· + 20#64) pc).trans nextT.2.2.2.2.1.symm), ?_⟩⟩
  intro r member
  simp only [setupRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact (nextS.2.2.2.1.trans firstS.2.2.2.1).trans
      ((same.regs 2#5 (by decide)).trans (nextT.2.2.2.1.trans firstT.2.2.2.1).symm)
  · exact (nextS.2.1.trans firstS.2.1).trans
      ((same.regs 10#5 (by decide)).trans (nextT.2.1.trans firstT.2.1).symm)
  · exact (nextS.2.2.1.trans firstS.2.2.1).trans (data.trans (nextT.2.2.1.trans firstT.2.2.1).symm)
  · exact (nextS.1.trans firstS.1).trans (nextT.1.trans firstT.1).symm

set_option maxRecDepth 8192 in
theorem seedUpdate_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (ps : SeedUpdatePlacement s) (pt : SeedUpdatePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (is : SeedUpdatePublicInput s) (it : SeedUpdatePublicInput t) (data : seedUpdateInput s = seedUpdateInput t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedUpdateExit s) ∧ BorrowedSailTrace b.protected t es (seedUpdateExit t) ∧ es.length ≤ 2048 := by
  have equalFront := updateInitial_observed same
  have initS := borrowedSegment_observed ps.initial (by decide +kernel) (by decide +kernel) initial_decode rs
  have initT := borrowedSegment_observed pt.initial (by decide +kernel) (by decide +kernel) initial_decode rt
  obtain ⟨pc, gate⟩ := beforeCopyPublic same is it data
  have blocksS := borrowedSegment_observed ps.noBlocks (by decide +kernel) (by decide +kernel) checkBlocks_decode
    (rs.preserved initS.permissions)
  have blocksT := borrowedSegment_observed pt.noBlocks (by decide +kernel) (by decide +kernel) checkBlocks_decode
    (rt.preserved initT.permissions)
  have afterS := initS.append blocksS
  have afterT := (equalFront.symm ▸ initT).append ((noBlocks_observed pc).symm ▸ blocksT)
  have flow : publicPath seedUpdateCopySetup setupRegisters = some setupOutputs := by decide +kernel
  obtain ⟨_, prepS, prepT, prepared, c0⟩ := borrowedSegment_matchedPublic_count ps.copySetup pt.copySetup
    (rs.preserved afterS.permissions) (rt.preserved afterT.permissions)
    (by decide +kernel) (by decide +kernel) copySetup_decode flow gate
  have beforeS := afterS.append prepS
  have beforeT := afterT.append prepT
  have count (u : CPU) (input : SeedUpdatePublicInput u) : (seedUpdateBeforeCopy u).reg 6#5 = 32#64 :=
    (seedUpdateBeforeCopy_result u input.empty input.size).count
  have copyRegisters : PublicFlow [0, 2, 6, 7, 9] (seedUpdateBeforeCopy s) (seedUpdateBeforeCopy t) := by
    refine ⟨prepared.pc, ?_⟩
    intro r seen
    by_cases index : r = 6#5
    · subst r
      exact (count s is).trans (count t it).symm
    · have small : ∀ r : Reg, r ≠ 6#5 → r ∈ [0, 2, 6, 7, 9] → r ∈ setupOutputs := by decide +kernel
      exact prepared.regs r (small r index seen)
  obtain ⟨_, copyS, copyT, c1⟩ := seedCopy_sailTracePublic_count ps.copy pt.copy
    (rs.preserved beforeS.permissions) (rt.preserved beforeT.permissions) copyRegisters
  refine ⟨_, beforeS.append copyS, beforeT.append copyT, ?_⟩
  simp only [List.length_append, c0, observePolyCode_length]
  have short : seedUpdateInitial.length + seedUpdateCheckBlocks.length + seedUpdateCopySetup.length ≤ 128 := by decide +kernel
  omega

set_option maxRecDepth 8192 in
theorem seedUpdate_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (ps : SeedUpdatePlacement s) (pt : SeedUpdatePlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t)
    (is : SeedUpdatePublicInput s) (it : SeedUpdatePublicInput t) (data : seedUpdateInput s = seedUpdateInput t) :
    ∃ es, BorrowedSailTrace a.protected s es (seedUpdateExit s) ∧ BorrowedSailTrace b.protected t es (seedUpdateExit t) := by
  obtain ⟨es, a, b, _⟩ := seedUpdate_sailTracePublic_count ps pt rs rt same is it data
  exact ⟨es, a, b⟩

end Crypto.SHA512Block.RISCV64
