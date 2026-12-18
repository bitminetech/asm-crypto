import Proofs.BlsAggregate.RISCVAdditionImage
import Proofs.BlsAggregate.RISCVCompressionImage

set_option maxRecDepth 26000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.Baseline (BorrowScope Region CallAccess)
open Crypto.RISCV64 (CPU Addr Access Memory MemorySchedule BorrowAgreement memoryEvent)
open Crypto.BlsG2Uncompress.RISCV64 (Walk Stable TextImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_read64 restricted_scope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

open Crypto.BlsAggregate.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)

variable {o b s t u : CPU} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {e f : List (List Access)} {base : Addr}

open Crypto.BlsG2Uncompress.RISCV64 (read_region write_region)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees RAMWindow)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsAggregate.Image (riscvFetchSuffix)
open Crypto.HMACSHA256 (stackRegion)

structure Entry (o : CPU) : Prop extends Rights o where
  parser : ParserImage (Child.parse.receiver o.pc) o
  addition : AdditionImage (Child.add.receiver o.pc) o
  compression : CompressionImage (Child.compress.receiver o.pc) o
  fetchSuffix : ∀ i, (fits : i < riscvFetchSuffix.size) →
    o.mem.read8 (o.pc + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvFetchSuffix[i].toBitVec

private theorem link_aligned (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]



theorem Entry.resources (a : Entry o) (ram : RAM o) : Resources o := by
  have g := a.placed.good
  have sv := g.extent 3488 112 (by change 3488+112 ≤ 3600;decide)
  have saved : ((layoutAt o).savedArea).base = o.reg 2#5 - 112#64 := by rw [g.saved_eq];rfl
  have sa : ((layoutAt o).savedArea).base.toNat % 8 = 0 := by
    have align := a.alignedStack
    have room : 3600 ≤ (o.reg 2#5).toNat := g.room
    rw [saved,BitVec.toNat_sub_of_le (by change 112 ≤ (o.reg 2#5).toNat;omega)]
    change ((o.reg 2#5).toNat - 112) % 8 = 0
    omega
  have sub : ∀ x, (layoutAt o).savedArea.Contains x → (layoutAt o).area.Contains x :=
    g.inside 3488 112 (by change 3488+112 ≤ 3600;decide)
  have headerSize : 24 ≤ (header o).region.bytes := by
    change 24 ≤ (header o).size
    have := a.placed.input.fits
    have := a.placed.input.afterHeader
    omega
  refine {
    placed := a.placed, code := a.code, aligned := a.aligned
    parse := fun rs lt z => a.toRights.parse a.parser rs lt z
    add := fun rs z => a.toRights.add a.addition rs z
    compress := fun rs z => a.toRights.encoding a.compression ram rs z
    one := a.one,link := link_aligned _ a.link
    saveWrite := ?_,saveRead := ?_,lo := ?_,hi := ?_,pool := ?_,write := ?_ }
  · intro j
    rw [← saved]
    exact write_region o.mem _ sv (fun x h => a.stackWrite x (sub x h)) .double (8 * j.val)
      (by change 8 * j.val + 8 ≤ 112;omega) sa (by change 8 * j.val % 8 = 0;omega)
  · intro j
    rw [← saved]
    exact read_region o.mem _ sv (fun x h => a.stackRead x (sub x h)) .double (8 * j.val)
      (by change 8 * j.val + 8 ≤ 112;omega) sa (by change 8 * j.val % 8 = 0;omega)
  · exact read_region o.mem _ a.placed.input.valid a.inputRead .double 8
      (by change 16 ≤ _;omega) a.placed.input.baseAligned (by decide)
  · exact read_region o.mem _ a.placed.input.valid a.inputRead .double 16
      headerSize a.placed.input.baseAligned (by decide)
  · intro n hn
    exact read_region o.mem _ a.placed.pool a.poolRead .double (8*n) (by change 8*n+8 ≤ 48;omega)
      a.placed.poolAligned (by change 8*n % 8 = 0;omega)
  · intro n hn
    have low : (layoutAt o).workspace.base = (layoutAt o).low := by rw [Stack.workspace_eq]
    rw [← low]
    exact write_region o.mem _ g.workspace_valid (fun x h => a.stackWrite x (a.toRights.inside x h))
      .double (8*n) (by change 8*n+8 ≤ 864;omega)
      (by rw [low];exact a.toRights.low) (by change 8*n % 8 = 0;omega)

def wrapperArea (base : Addr) : Region := ⟨base,byteLength riscvInstructions + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ (header s).region.Contains p ∨
    (oneLiteral base).Contains p ∨ parserShared (Child.parse.receiver base) p ∨
    addShared (Child.add.receiver base) p ∨ compressionShared (Child.compress.receiver base) p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  disjoint : ∀ p, (scopeAt base cpu).exclusive p → ¬(scopeAt base cpu).shared p
  invocation : Entry (view (scopeAt base cpu) cpu)

noncomputable def Call.localCPU (c : Call base) : CPU := view (scopeAt base c.cpu) c.cpu

structure Call.Environment (c : Call base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

theorem Call.resources (c : Call base) (env : c.Environment) : Resources c.localCPU :=
  c.invocation.resources ⟨fun x h => env.ram x (.inr (.inl h)),fun x h => env.ram x (.inr (.inr h))⟩

#print axioms Entry.resources
#print axioms Call.resources

end Crypto.BlsAggregate.RISCV64
