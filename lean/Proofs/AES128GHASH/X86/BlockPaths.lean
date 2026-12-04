import Proofs.AES128GHASH.X86.BodiesReplay

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event ScalarLeaf scalar_accesses_defined)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority loadWord move)
open Crypto.HMACSHA256.X86_64 (scalar_accesses)

theorem data_grants_of_trace {authority : Authority} {s : Cpu} {off : Nat} {ops : List Instr}
    (check : checkFragment off ops = true)
    (grants : ∀ a ∈ dataTrace ops s, DataPermitted authority a) : DataGrants authority ops s := by
  induction ops generalizing s off with
  | nil => trivial
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at check
    obtain ⟨⟨⟨_, accepted⟩, _⟩, tail⟩ := check
    obtain ⟨⟨form, shape⟩, _⟩ := Option.isSome_iff_exists.mp accepted
    have scalar : ScalarLeaf i := ⟨form, shape⟩
    obtain ⟨events, known⟩ := scalar_accesses_defined i s scalar
    have obs : accesses s i = some events := (common_accesses (.scalar scalar)).trans ((scalar_accesses scalar).trans known)
    have all : ∀ a ∈ events ++ dataTrace rest (X86.step i s), DataPermitted authority a := by
      simpa only [dataTrace, obs, Option.getD_some] using grants
    exact ⟨⟨events, obs, fun a h => all a (List.mem_append_left _ h)⟩,
      ih tail (fun a h => all a (List.mem_append_right _ h))⟩

private theorem absorb_trace (s : Cpu) (dst : GPR) (off : Val) (width : Nat) :
    dataTrace (absorb dst off width) s = [⟨false, s.regs.get .rdx + off, 8⟩] := by
  change [(⟨false, (fromReg .rdx off).addr s (s.rip + BitVec.ofNat 64 width), 8⟩ : DataAccess)] = _
  simp [fromReg, Ea.addr, Ea.offset, BitVec.add_comm]

theorem prepare_trace (s : Cpu) (live : s.ms = none) :
    dataTrace prepareBlock s =
      [⟨false, s.regs.get .rdx, 8⟩, ⟨false, s.regs.get .rdx + 8#64, 8⟩] := by
  let first := execute (absorb .r8 0 3) s
  have pointer : first.regs.get .rdx = s.regs.get .rdx :=
    (absorb_effect s .r8 0 3 live (by decide)).2.2.2.2.2 .rdx (by decide) (by decide)
  simp only [prepareBlock, data_trace_append, absorb_trace]
  rw [show (execute (absorb .r8 0 3) s).regs.get .rdx = s.regs.get .rdx from pointer]
  have noAdvance (t : Cpu) : dataTrace advanceBlock t = [] := rfl
  have noInit (t : Cpu) : dataTrace prepareRounds t = [] := rfl
  simp only [noAdvance, noInit, List.append_nil]
  have start : s.regs.get .rdx + (0 : Val) = s.regs.get .rdx := by
    change s.regs.get .rdx + 0#64 = _
    rw [BitVec.add_zero]
  have lower : s.regs.get .rdx + (8 : Val) = s.regs.get .rdx + 8#64 := rfl
  rw [start, lower]
  rfl

private theorem prepare_checked : checkFragment 0x5b prepareBlock = true := by decide +kernel
private theorem commit_checked : checkFragment 0xcd commitBlock = true := by decide +kernel

def block_code : List Instr := prepareBlock ++ multiplicationCode 128 ++ commitBlock

attribute [local irreducible] execute multiply multiplicationCode

set_option maxRecDepth 8192 in
theorem replay_block {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + 0x5b#64) (code : CodeAuthority imageBytes base authority)
    (image : loaded base s) (targets : TargetAddresses base) (live : s.ms = none) (df : s.flags.df = false)
    (high : DataPermitted authority ⟨false, s.regs.get .rdx, 8⟩)
    (low : DataPermitted authority ⟨false, s.regs.get .rdx + 8#64, 8⟩) :
    ∃ events, Replay base authority s block_code events (runBlock s) := by
  let start := execute prepareBlock s
  have prep : Prepared s start := prepare_effect s live
  have grants := data_grants_of_trace prepare_checked (s := s) (authority := authority) (fun a present => by
    rw [prepare_trace s live] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · exact high
    · exact low)
  obtain ⟨eStart, first⟩ := replay_fragment prepare_checked pc image code grants prep.active df
  have atMultiply : start.rip = base + 0x87#64 := by rw [prep.pc, pc, BitVec.add_assoc]; rfl
  have empty : (values start.regs).sum = ⟨0, 0⟩ := congrArg LimbsState.sum prep.values
  obtain ⟨eMultiply, multiplyPath, keptDF⟩ := replay_multiply atMultiply (first.keeps_code code image)
    code prep.active (prep.direction.trans df) prep.rounds empty 128 (by decide)
  let reduced := multiply start 128
  have canonicalStart : canonical start.rip = true := by rw [atMultiply]; exact targets.product
  have finished := multiply_effect start prep.active canonicalStart prep.rounds empty 128 (by decide)
  have arrived : reduced.rip = base + 0xcd#64 := by
    have rel : reduced.rip = start.rip + 70#64 := by simpa using finished.2.2.2.1
    rw [rel, atMultiply, BitVec.add_assoc]
    rfl
  have resultLive : (execute commitBlock reduced).ms = none := by
    have outer : canonical (s.rip - 48#64) = true := by
      rw [pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact targets.header
    have inner : canonical (s.rip + 44#64) = true := by rw [pc, BitVec.add_assoc]; exact targets.product
    exact (run_block_effect s live inner outer).active
  have simple : DataGrants authority commitBlock reduced :=
    data_grants_of_trace commit_checked (fun a present => (List.not_mem_nil (show a ∈ [] from present)).elim)
  obtain ⟨eEnd, last⟩ := replay_fragment commit_checked arrived
    ((first.append multiplyPath).keeps_code code image) code simple resultLive keptDF
  unfold block_code runBlock
  simp only [List.append_assoc]
  exact ⟨eStart ++ (eMultiply ++ eEnd), first.append (multiplyPath.append last)⟩

#print axioms replay_block
end AES128GHASH.X86_64
