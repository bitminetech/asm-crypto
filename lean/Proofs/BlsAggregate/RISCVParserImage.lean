import Proofs.BlsAggregate.RISCVSpace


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

open Crypto.BlsG2Uncompress.RISCV64 (callerStack callerInput callerOutput proofView scope Invocation
  WrapperImage OneLiteral CallerLayout)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read restricted_write)
open Crypto.HMACSHA256 (stackRegion)

theorem view_read_byte {sc : BorrowScope} {m : Memory} {p : Addr} (held : sc.protected p)
    (ok : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  rw [restricted_read (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [BitVec.add_zero] using held)]
  exact ok

theorem view_write_byte {sc : BorrowScope} {m : Memory} {p : Addr} (held : sc.exclusive p)
    (ok : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  rw [restricted_write (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [BitVec.add_zero] using held)]
  exact ok

def parserShared (base x : Addr) :=
  (BlsG2Uncompress.RISCV64.wrapperArea base).Contains x ∨
  (BlsG2Uncompress.RISCV64.oneRegion base).Contains x ∨
  (BlsG2Uncompress.RISCV64.twistArea base).Contains x ∨
  BlsG2Uncompress.RISCV64.parserShared base x ∨
  (∃ t, BlsG2Uncompress.RISCV64.arithmeticShared base t x) ∨
  BlsG2Uncompress.RISCV64.rootShared base x ∨ BlsG2Uncompress.RISCV64.signShared base x

structure AtImage (base : Addr) (shared : Addr → Prop) (o s : CPU) : Prop where
  pc : s.pc = base
  stack : s.reg 2#5 = (layoutAt o).low
  permissions : s.mem.perm = o.mem.perm
  unchanged : ∀ x, shared x → s.mem.cells x = o.mem.cells x

theorem Rights.image {shared : Addr → Prop} (a : Rights o)
    (away : ∀ x, shared x → ¬(layoutAt o).area.Contains x)
    (rs : Reached o s) (pc : s.pc = base) (sp : s.reg 2#5 = (layoutAt o).low)
    (stable : Preserves (layoutAt o) (savedMemory o) s.mem) : AtImage base shared o s :=
  ⟨pc,sp,rs.permissions,fun x h => a.unchanged stable x (away x h)⟩

structure ParserPosition (base : Addr) (o s : CPU) : Prop extends AtImage base (parserShared base) o s where
  slot : ∃ i < (header o).count, callerInput s = (header o).slot i
  point : callerOutput s = (layoutAt o).point

/-- Static text and table placement for each admissible signature address. -/
structure ParserImage (base : Addr) (o : CPU) : Prop where
  away : ∀ x, parserShared base x → ¬(layoutAt o).area.Contains x
  wrapper : ∀ t, ParserPosition base o t → WrapperImage base (proofView base t)
  one : ∀ t, ParserPosition base o t → OneLiteral base (proofView base t)
  layout : ∀ t, ParserPosition base o t → Nonempty (CallerLayout base (proofView base t))

theorem Rights.parse (a : Rights o) (img : ParserImage (Child.parse.receiver o.pc) o)
    (rs : Reached o s) (lt : i < (header o).count) (h : Parsing o i k p s) :
    ∃ c : Invocation (Child.parse.receiver o.pc), c.cpu = s := by
  let base := Child.parse.receiver o.pc
  have input : callerInput s = (header o).slot i := by rw [callerInput,h.source];rfl
  have point : callerOutput s = (layoutAt o).point := by rw [callerOutput,h.dest,Stack.point_eq]
  have stack : callerStack s = stackRegion (layoutAt o).low 1936 := by rw [callerStack,h.regs.stack];rfl
  have ready : ParserPosition base o s :=
    ⟨a.image img.away rs h.entry h.regs.stack h.acc.stable,⟨i,lt,input⟩,point⟩
  obtain ⟨layout⟩ := img.layout s ready
  have sub := a.child (n := 1936) (by decide)
  have inside x (hx : (callerStack s).Contains x) := sub.2.1 x (stack ▸ hx)
  have dest x (hx : (callerOutput s).Contains x) := a.inside x (a.placed.good.point_inside x (point ▸ hx))
  have src x (hx : (callerInput s).Contains x) := a.placed.input.slot_inside i lt x (input ▸ hx)
  have dis : (layoutAt o).area.Disjoint (callerInput s) :=
    fun x h => a.placed.listStack x ⟨src x h.2,h.1⟩
  have room : 1936 ≤ (s.reg 2#5).toNat := by
    rw [h.regs.stack];exact Nat.le_trans (by decide : 1936 ≤ 2624) a.placed.good.child_room
  refine ⟨{
    cpu := s, entry := h.entry, returnAligned := ?_, separated := ?_
    memory := ⟨room,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    output := ?_, wrapper := img.wrapper s ready, aligned := a.childAligned .parse,
    one := img.one s ready, layout := layout },rfl⟩
  · rw [h.link];exact a.linkAt 194 (by decide)
  · intro x own shared
    have hit : (layoutAt o).area.Contains x := own.elim (inside x) (dest x)
    rcases shared with z|z|z|z|z|z|z|z
    · exact dis x ⟨hit,z⟩
    · exact img.away x (.inl z) hit
    · exact img.away x (.inr (.inl z)) hit
    · exact img.away x (.inr (.inr (.inl z))) hit
    · exact img.away x (.inr (.inr (.inr (.inl z)))) hit
    · exact img.away x (.inr (.inr (.inr (.inr (.inl ⟨s,z⟩))))) hit
    · exact img.away x (.inr (.inr (.inr (.inr (.inr (.inl z)))))) hit
    · exact img.away x (.inr (.inr (.inr (.inr (.inr (.inr z)))))) hit
  · change (s.reg 2#5).toNat % 16 = 0
    rw [h.regs.stack];exact a.stack
  · change (s.reg 10#5).toNat % 8 = 0
    rw [h.source];exact a.placed.input.aligned i
  · change (s.reg 11#5).toNat % 8 = 0
    rw [h.dest];exact (by simpa only [Stack.point_eq] using a.point)
  · change (callerInput s).Valid
    rw [input];exact a.placed.input.slot_valid i lt
  · change (callerOutput s).Valid
    rw [point];exact a.pointValid
  · exact fun x hx => dis x ⟨inside x hx.1,hx.2⟩
  · change (callerStack s).Disjoint (callerOutput s)
    rw [stack,point]
    exact fun x hx => sub.2.2 x ⟨hx.1,a.placed.good.point_inside x hx.2⟩
  · exact fun x hx => dis x ⟨dest x hx.1,hx.2⟩
  · exact fun x hx => view_read_byte (sc := scope base s) (.inl (.inl hx)) (rs.read (a.inputRead x (src x hx)))
  · exact fun x hx => view_read_byte (sc := scope base s) (.inr (.inl hx)) (rs.read (a.stackRead x (inside x hx)))
  · exact fun x hx => view_write_byte (sc := scope base s) (.inl hx) (rs.write (a.stackWrite x (inside x hx)))
  · exact fun x hx => view_write_byte (sc := scope base s) (.inr hx) (rs.write (a.stackWrite x (dest x hx)))

#print axioms view_read_byte
#print axioms view_write_byte
#print axioms Rights.image
#print axioms Rights.parse

end Crypto.BlsAggregate.RISCV64
