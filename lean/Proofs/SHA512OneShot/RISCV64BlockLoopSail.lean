import Proofs.SHA512Block.RISCV64LoopDecode
import Proofs.SHA512OneShot.RISCV64BlockLoopResult
import Proofs.SHA512Block.RISCV64BlockPublicTrace

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (PublicFlow execute publicPath)
open Crypto.Reference.SHA512Block (Block)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace borrowedSegment_matchedPublic_count)

private def loopRegisters : List Reg := [0, 2, 10, 11, 12]
private def setupRegisters := (publicPath blockSetup loopRegisters).getD []
private def latchRegisters := (publicPath oneBlockTail loopRegisters).getD []

structure BlockStepPlacement (s : CPU) where
  setup : SegmentAccess blockHeaderImage blockSetup s (execute blockSetup s)
  core : BlockCorePlacement (execute blockSetup s)
  latch : SegmentAccess blockTailImage oneBlockTail (blockCore (execute blockSetup s)) (runBlock s)

def LoopPlacement : Nat → CPU → Prop
  | 0, _ => True
  | n + 1, s => BlockStepPlacement s ∧ LoopPlacement n (runBlock s)

set_option maxRecDepth 8192 in
theorem runBlock_sailTracePublic {s t : CPU} {a b : BorrowScope} {blockS blockT : Block}
    (ps : BlockStepPlacement s) (pt : BlockStepPlacement t)
    (is : CoreInput (execute blockSetup s) blockS) (it : CoreInput (execute blockSetup t) blockT)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow loopRegisters s t) :
    ∃ events, BorrowedSailTrace a.protected s events (runBlock s) ∧
      BorrowedSailTrace b.protected t events (runBlock t) ∧
      PublicFlow loopRegisters (runBlock s) (runBlock t) ∧ events.length ≤ 16400 := by
  have setupFlow : publicPath blockSetup loopRegisters = some setupRegisters := by decide +kernel
  obtain ⟨_, setupS, setupT, entered, setupCount⟩ := borrowedSegment_matchedPublic_count ps.setup pt.setup rs rt
    (by decide +kernel) (by decide +kernel) blockHeader_decode setupFlow same
  have coreRegs : ∀ r : Reg, r ∈ [0, 2, 10, 11, 25, 28] → r ∈ setupRegisters := by decide +kernel
  obtain ⟨_, coreS, coreT, computed, coreCount⟩ := blockCore_sailTracePublic_count is it ps.core pt.core
    (rs.preserved setupS.permissions) (rt.preserved setupT.permissions)
    ⟨entered.pc, fun r member => entered.regs r (coreRegs r member)⟩
  have input : PublicFlow loopRegisters (blockCore (execute blockSetup s)) (blockCore (execute blockSetup t)) := by
    refine ⟨computed.pc, ?_⟩
    intro r member
    by_cases counter : r = 12#5
    · subst r
      have ls := (blockCore_control (execute blockSetup s) blockS is).2.2.2
      have lt := (blockCore_control (execute blockSetup t) blockT it).2.2.2
      exact ls.trans ((entered.regs 12#5 (by decide +kernel)).trans lt.symm)
    · exact computed.regs r (by simpa [loopRegisters, counter] using member)
  have preS := setupS.append coreS
  have preT := setupT.append coreT
  have latchFlow : publicPath oneBlockTail loopRegisters = some latchRegisters := by decide +kernel
  obtain ⟨_, latchS, latchT, done, latchCount⟩ := borrowedSegment_matchedPublic_count ps.latch pt.latch
    (rs.preserved preS.permissions) (rt.preserved preT.permissions)
    (by decide +kernel) (by decide +kernel) blockTail_decode latchFlow input
  have restored : ∀ r : Reg, r ∈ loopRegisters → r ∈ latchRegisters := by decide +kernel
  refine ⟨_, preS.append latchS, preT.append latchT, ⟨done.pc, fun r member => done.regs r (restored r member)⟩, ?_⟩
  simp only [List.length_append, setupCount, latchCount]
  have short : blockSetup.length + oneBlockTail.length ≤ 16 := by decide +kernel
  omega

private structure PairedLoopTrace (a b : BorrowScope) (s t left right : CPU)
    (limit : Nat) : Type where
  events : List (List Crypto.RISCV64.Access)
  primary : BorrowedSailTrace a.protected s events left
  secondary : BorrowedSailTrace b.protected t events right
  route : PublicFlow loopRegisters left right
  budget : events.length ≤ limit

private theorem joinLoopTrace {a b : BorrowScope} {s t u v x y : CPU} {n m : Nat}
    (front : PairedLoopTrace a b s t u v n) (back : PairedLoopTrace a b u v x y m) :
    Nonempty (PairedLoopTrace a b s t x y (n + m)) := by
  refine ⟨⟨front.events ++ back.events, front.primary.append back.primary, front.secondary.append back.secondary,
    back.route, ?_⟩⟩
  rw [List.length_append]
  exact Nat.add_le_add front.budget back.budget

private theorem pairedStep {a b : BorrowScope} {s t : CPU} {head peer : Block}
    (ps : BlockStepPlacement s) (pt : BlockStepPlacement t)
    (is : CoreInput (execute blockSetup s) head) (it : CoreInput (execute blockSetup t) peer)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow loopRegisters s t) :
    Nonempty (PairedLoopTrace a b s t (runBlock s) (runBlock t) 16400) := by
  obtain ⟨events, left, right, route, length⟩ := runBlock_sailTracePublic ps pt is it rs rt same
  exact ⟨⟨events, left, right, route, length⟩⟩

private theorem placeSucc (n : Nat) (s : CPU) :
    LoopPlacement (n + 1) s ↔ BlockStepPlacement s ∧ LoopPlacement n (runBlock s) := Iff.rfl

private theorem inputCons (head : Block) (rest : List Block) (s : CPU) :
    LoopInputs (head :: rest) s ↔ CoreInput (execute blockSetup s) head ∧ LoopInputs rest (runBlock s) := Iff.rfl

attribute [local irreducible] runBlock LoopPlacement LoopInputs

private theorem replayLoop {a b : BorrowScope} (left right : List Block) (s t : CPU)
    (equal : left.length = right.length)
    (ps : LoopPlacement left.length s) (pt : LoopPlacement right.length t)
    (is : LoopInputs left s) (it : LoopInputs right t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow loopRegisters s t) :
    Nonempty (PairedLoopTrace a b s t (runBlocks left.length s) (runBlocks right.length t) (16400 * left.length)) := by
  induction left generalizing right s t with
  | nil =>
    have empty : right = [] := List.length_eq_zero_iff.mp equal.symm
    subst right
    rw [List.length_nil, runBlocks_zero, runBlocks_zero]
    exact ⟨⟨[], .nil _, .nil _, same, Nat.zero_le _⟩⟩
  | cons head rest ih =>
    cases right with
    | nil => simp at equal
    | cons peer more =>
      have lengths : rest.length = more.length := Nat.succ.inj equal
      rw [List.length_cons, placeSucc] at ps pt
      rw [inputCons] at is it
      obtain ⟨front⟩ := pairedStep ps.1 pt.1 is.1 it.1 rs rt same
      obtain ⟨back⟩ := ih more (runBlock s) (runBlock t) lengths ps.2 pt.2 is.2 it.2
        (rs.preserved front.primary.permissions) (rt.preserved front.secondary.permissions) front.route
      rw [List.length_cons, List.length_cons, runBlocks_succ, runBlocks_succ, Nat.mul_succ, Nat.add_comm]
      exact joinLoopTrace front back

theorem runBlocks_sailTracePublic {s t : CPU} {a b : BorrowScope} (left right : List Block)
    (equal : left.length = right.length)
    (ps : LoopPlacement left.length s) (pt : LoopPlacement right.length t)
    (is : LoopInputs left s) (it : LoopInputs right t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow loopRegisters s t) :
    ∃ events, BorrowedSailTrace a.protected s events (runBlocks left.length s) ∧
      BorrowedSailTrace b.protected t events (runBlocks right.length t) ∧
      PublicFlow loopRegisters (runBlocks left.length s) (runBlocks right.length t) ∧
      events.length ≤ 16400 * left.length := by
  obtain ⟨out⟩ := replayLoop left right s t equal ps pt is it rs rt same
  exact ⟨out.events, out.primary, out.secondary, out.route, out.budget⟩

end Crypto.SHA512OneShot.RISCV64
