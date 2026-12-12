import Proofs.KzgRootsOfUnity.Qualified.X86ProductResources

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.Kzg.FrPow.X86_64 (block_agrees same_cell_of_read)
open Crypto.Kzg.FrMul.X86_64 (resultRegion leftRegion rightRegion scratchRegion linkRegion callScope)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def initialBound : Nat := 130 + Crypto.Kzg.FrFromU64.X86_64.stepBound + Crypto.Kzg.FrPow.X86_64.stepBound

structure LoopStart {base : Val} {s : Cpu} {order : Nat} (c : ScopedInvocation base s order) (out : Cpu) (i : Nat) : Prop where
  path : ∃ events : List Event, events.length ≤ initialBound + 1000 * (i - 1) ∧ LinkedReplay base c.authority s events out
  pc : out.rip = base + 0xa4#64
  stack : out.regs.get .rsp = locals s
  table : out.regs.get .rbx = s.regs.get .rsi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  index : out.regs.get .r12 = BitVec.ofNat 64 i
  value : (readLimbs out.mem (locals s + 32#64)).value = encodeValue (root order)
  live : out.ms = none
  saves : ∀ p, (savedArea s).Contains p → out.mem.read p = (afterRootFrame s).mem.read p
  written : Prefix (byteView out.mem) (s.regs.get .rsi) order i

theorem FirstValue.loop_start {base : Val} {s first t : Cpu} {order : Nat} {c : ScopedInvocation base s order}
    (r : FirstValue c first t)
    (saved : ∀ p, (savedArea s).Contains p → t.mem.read p = (afterRootFrame s).mem.read p) : LoopStart c t 1 :=
  ⟨by simpa using r.path, r.pc, r.stack, r.table, r.orderReg, r.index, r.value, r.live, saved, r.written⟩

def multiplyFrontEvents (s : Cpu) :=
  publicEvents testIndex s ++ publicEvents productCode (afterGuard s)

def iterationEvents (s : Cpu) :=
  (multiplyFrontEvents s ++ Crypto.Kzg.FrMul.X86_64.observe Crypto.Kzg.FrMul.X86_64.program (loopProduct s)) ++
    publicEvents advanceIndex (productOutput (loopProduct s))

structure IterationTrace (base : Val) (a : Authority) (s t : Cpu) (i : Nat) : Prop where
  path : LinkedReplay base a s (iterationEvents s) t
  args : ProductArgs base s (loopProduct s) i
  input : Crypto.Kzg.FrMul.X86_64.Inputs (loopProduct s) (multiplyBase base)
  returnPC : (productOutput (loopProduct s)).rip = base + 0xc1#64
  live : (productOutput (loopProduct s)).ms = none
  bound : (iterationEvents s).length ≤ 1000

theorem product_prefix {base : Val} {s t : Cpu} {order i : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart c t i) (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    (∃ prior : List Event, prior.length ≤ initialBound + 1000 * (i - 1) ∧
      LinkedReplay base c.authority s (prior ++ multiplyFrontEvents t) (loopProduct t)) ∧
      ProductArgs base t (loopProduct t) i ∧
      LinkedReplay base c.authority t (multiplyFrontEvents t) (loopProduct t) := by
  obtain ⟨_, prefixBound, frontPath⟩ := current.path
  let guarded := afterGuard t
  have exitCanonical := ((c.code .roots).code 0xc7 (by decide +kernel)).1
  have mulCanonical : canonical (multiplyBase base) = true := by
    have h := c.multiplyCode.code 0 (by decide +kernel)
    simpa using h.1
  have guardPC := guard_pc current.pc current.live current.index current.orderReg more.le fits exitCanonical
  rw [if_pos more] at guardPC
  have exitPlace : t.rip + 35#64 = base + 0xc7#64 := by rw [current.pc, BitVec.add_assoc]; rfl
  have guardFacts := guard_effect t current.live (exitPlace.symm ▸ exitCanonical)
  have active : guarded.ms = none := guardFacts.2.2.2
  have prefixData : DataGrants c.authority testIndex t := by
    exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have guard_fragment : Wrapper.roots.checkFragment 0xa4 testIndex = true := by decide +kernel
  have test := fragment_replay guard_fragment current.pc
    (frontPath.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) prefixData active
  have front := frontPath.append test
  have arguments := product_args current.pc current.live current.index current.orderReg positive more fits exitCanonical mulCanonical
  have info : DataGrants c.authority productCode guarded := by
    unfold productCode
    rw [data_grants_append]
    have held : guarded.regs = t.regs := guardFacts.2.1
    have reg := (loop_args guarded active).1
    have stack : (execute loopArguments guarded).regs.get .rsp = locals s := by
      rw [reg, held]
      simpa (config := {decide := true}) [Regs.get_set_ne] using current.stack
    exact ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩,
      ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
      call_data c.toInvocation x86MultiplyDelta x86MultiplyCall stack⟩
  have argument_fragment : Wrapper.roots.checkFragment 0xa9 productCode = true := by decide +kernel
  have call := fragment_replay argument_fragment guardPC
    (front.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) info arguments.live
  exact ⟨⟨_, prefixBound, frontPath.append (test.append call)⟩, arguments, test.append call⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem iterate_segment {base : Val} {s t : Cpu} {order i : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart c t i) (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    ∃ out, LoopStart c out (i + 1) ∧ IterationTrace base c.authority t out i := by
  obtain ⟨⟨prior, prefixBound, walk⟩, called, start⟩ := product_prefix c current positive more fits
  let u := loopProduct t
  obtain ⟨sp, dest, src, point⟩ := product_region_placement called current.stack current.table
  have linkValid : (linkRegion u).Valid := by
    rw [product_link sp]
    exact regionSlice_valid _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide)
  have linkIn (p : Val) (inside : (linkRegion u).Contains p) : (stackArea s).Contains p := by
    rw [product_link sp] at inside
    exact regionSlice_inside _ _ _ c.stackValid (by change 200 + 8 ≤ 328; decide) p inside
  have childWrite (p : Val) (outside : ¬(linkRegion u).Contains p) : u.mem.read p = t.mem.read p := by
    have apart : 8 ≤ (p - (t.regs.get .rsp - 8#64)).toNat := by
      rw [← called.stack]
      exact caller_outside_delta _ linkValid _ outside
    rw [called.memory, Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ apart]
  have predLt : i - 1 < order := by omega
  have leftWords : readLimbs u.mem (leftRegion u).base = readLimbs t.mem (leftRegion u).base := by
    refine block_agrees _ (src.symm ▸ element_valid c.tableValid predLt) (by rfl) ?_
    intro p held
    rw [src] at held
    apply same_cell_of_read
    exact childWrite p (fun hit => c.stackTable p ⟨linkIn p hit, element_contains c.tableValid predLt held⟩)
  have pointValid : (rightRegion u).Valid := by
    rw [point]
    exact regionSlice_valid _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide)
  have rightWords : readLimbs u.mem (rightRegion u).base = readLimbs t.mem (rightRegion u).base := by
    refine block_agrees _ pointValid (by rfl) ?_
    intro p held
    rw [point] at held
    apply same_cell_of_read
    refine childWrite p (fun hit => regionSlices_disjoint _ _ _ _ _ c.stackValid
      (by change 200 + 8 ≤ 240; decide) (by change 240 + 32 ≤ 328; decide) p ⟨?_, held⟩)
    rwa [← product_link sp]
  have leftValue : (readLimbs u.mem (leftRegion u).base).value = encodeValue (Fr.powNat (root order) (i - 1)) := by
    rw [leftWords, src]
    exact current.written _ (by omega)
  have pointBase : (rightRegion u).base = locals s + 32#64 := by
    change u.regs.get .rsi = _
    rw [called.root, current.stack]
  have rightValue : (readLimbs u.mem (rightRegion u).base).value = encodeValue (root order) := by
    rw [rightWords, pointBase]
    exact current.value
  have rightBound := rightValue.symm ▸ encoded_canonical (root order)
  obtain ⟨inner, cpuEq, authEq⟩ := product_invocation c walk called current.stack current.table positive more rightBound
  have innerData : ProductData (base := base) inner.authority inner.cpu :=
    ⟨⟨inner.scratch.extent, inner.left.extent, inner.right.extent, inner.resultExtent, inner.scratchLeft, inner.scratchRight⟩,
      inner.stackExtent, inner.stackResult, inner.inputs, inner.code, inner.codeRights, inner.dataRights, inner.returnCanonical⟩
  rw [cpuEq, authEq] at innerData
  have native := innerData.execute _ _ leftValue rightValue
  have after := walk.append native.path
  have returnPc := native.pc.trans called.link
  have target := ((c.code .roots).code 0xa4 (by decide +kernel)).1
  have latched := latch_effect returnPc native.live target
  have tailData : DataGrants c.authority advanceIndex (productOutput u) :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  have latch_fragment : Wrapper.roots.checkFragment 0xc1 advanceIndex = true := by decide +kernel
  have tail := fragment_replay latch_fragment returnPc
    (after.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) tailData latched.2.2.2
  let out := afterLatch (productOutput u)
  have heldRead (p : Val) (noScratch : ¬(scratchRegion u).Contains p)
      (noLink : ¬(linkRegion u).Contains p) (noResult : ¬(element (s.regs.get .rsi) i).Contains p) :
      out.mem.read p = t.mem.read p := by
    have outMem : out.mem = (productOutput u).mem := latched.2.2.1
    rw [outMem]
    exact (native.frame p noScratch (fun hit => noResult (dest ▸ hit))).trans (childWrite p noLink)
  have scratchIn (p : Val) (inside : (scratchRegion u).Contains p) : (stackArea s).Contains p := by
    rw [product_scratch sp] at inside
    exact regionSlice_inside _ _ _ c.stackValid (by change 160 + 40 ≤ 328; decide) p inside
  have eventBound : (iterationEvents t).length ≤ 1000 := by
    have obs_length (ops : List Instr) (cpu : Cpu) :
        (Crypto.Kzg.FrMul.X86_64.observe ops cpu).length = ops.length := by
      induction ops generalizing cpu with
      | nil => rfl
      | cons op tail ih => exact congrArg (· + 1) (ih (step op cpu))
    simp only [iterationEvents, multiplyFrontEvents, List.length_append, public_length, obs_length]
    decide +kernel
  have block := (start.append native.path).append tail
  have total : LinkedReplay base c.authority s (prior ++ iterationEvents t) out := by
    simpa only [iterationEvents, List.append_assoc] using after.append tail
  have totalBound : (prior ++ iterationEvents t).length ≤ initialBound + 1000 * (i + 1 - 1) := by
    rw [List.length_append]
    omega
  refine ⟨out, ⟨⟨_, totalBound, total⟩, latched.1, ?_, ?_, ?_, ?_, ?_, latched.2.2.2, ?_, ?_⟩,
    ⟨(start.append native.path).append tail, called, innerData.inputs, returnPc, native.live, eventBound⟩⟩
  · change out.regs.get .rsp = _
    rw [latched.2.1, Regs.get_set_ne _ _ _ _ (by decide), native.stack, called.stack, BitVec.sub_add_cancel]
    exact current.stack
  · change out.regs.get .rbx = _
    rw [latched.2.1, Regs.get_set_ne _ _ _ _ (by decide), native.rbx, called.kept _ (by simp)]
    exact current.table
  · change out.regs.get .rbp = _
    rw [latched.2.1, Regs.get_set_ne _ _ _ _ (by decide), native.rbp, called.kept _ (by simp)]
    exact current.orderReg
  · change out.regs.get .r12 = _
    rw [latched.2.1, Regs.get_set_same, native.r12, called.kept _ (by simp), current.index, BitVec.ofNat_add]
  · have agrees : readLimbs out.mem (rightRegion u).base = readLimbs t.mem (rightRegion u).base := by
      refine block_agrees _ pointValid (by rfl) ?_
      intro p hit
      have inPoint : (regionSlice (stackArea s) 240 32).Contains p := point ▸ hit
      refine same_cell_of_read (heldRead p ?_ ?_ ?_)
      · exact fun scratch => regionSlices_disjoint _ _ _ _ _ c.stackValid
          (by change 160 + 40 ≤ 240; decide) (by change 240 + 32 ≤ 328; decide) p
          ⟨product_scratch sp ▸ scratch, inPoint⟩
      · exact fun link => regionSlices_disjoint _ _ _ _ _ c.stackValid
          (by change 200 + 8 ≤ 240; decide) (by change 240 + 32 ≤ 328; decide) p
          ⟨product_link sp ▸ link, inPoint⟩
      · exact fun output => c.stackTable p
          ⟨regionSlice_inside _ _ _ c.stackValid (by change 240 + 32 ≤ 328; decide) p inPoint,
            element_contains c.tableValid more output⟩
    rw [← pointBase, agrees, pointBase]
    exact current.value
  · intro p hit
    refine (heldRead p ?_ ?_ ?_).trans (current.saves p hit)
    · exact fun scratch => regionSlices_disjoint _ 160 40 280 48 c.stackValid
        (by decide) (by change 280 + 48 ≤ 328; decide) p ⟨product_scratch sp ▸ scratch, hit⟩
    · exact fun link => regionSlices_disjoint _ 200 8 280 48 c.stackValid
        (by decide) (by change 280 + 48 ≤ 328; decide) p ⟨product_link sp ▸ link, hit⟩
    · exact fun output => c.stackTable p
        ⟨regionSlice_inside _ _ _ c.stackValid (by change 280 + 48 ≤ 328; decide) p hit, element_contains c.tableValid more output⟩
  · have val : (readLimbs out.mem (element (s.regs.get .rsi) i).base).value = encodeValue (Fr.powNat (root order) i) := by
      rw [show out.mem = (productOutput u).mem from latched.2.2.1, ← dest, ← next_power order i positive]
      exact native.value
    exact prefix_step c.tableValid more current.written val (fun p inside outside => same_cell_of_read
      (heldRead p (fun scratch => c.stackTable p ⟨scratchIn p scratch, inside⟩)
        (fun link => c.stackTable p ⟨linkIn p link, inside⟩) outside))

theorem iterate {base : Val} {s t : Cpu} {order i : Nat} (c : ScopedInvocation base s order)
    (current : LoopStart c t i) (positive : 0 < i) (more : i < order) (fits : order ≤ 2 ^ 32) :
    ∃ out, LoopStart c out (i + 1) := by
  obtain ⟨out, next, _⟩ := iterate_segment c current positive more fits
  exact ⟨out, next⟩

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
