import Proofs.Secp256k1Decompress.X86Return

namespace Crypto.Secp256k1.Decompress.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Base.ByteOrder (toBE)

def done (s : Cpu) := execute endCode s
def endTrace (s : Cpu) := parentTrace endCode s

structure Done (s t : Cpu) : Prop where
  status : t.regs.get .rax = 0#64
  pc : t.rip = s.rip + 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  memory : t.mem = s.mem
  live : t.ms = none

theorem done_effect (s : Cpu) (live : s.ms = none) : Done s (done s) := by
  unfold done endCode
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [show (⟨.mov .d (.reg .rax) (.imm 0), 5⟩ : Instr) =
    Crypto.Poly1305.X86_64.immediate .rax 0 from rfl,
    Crypto.Poly1305.X86_64.immediate_effect _ _ _ (by decide) live]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,live]

theorem Invocation.end_path {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr}
    (path : LinkedReplay (family base) a s tr u) (p : Positioned base s u (pastStore true)) :
    LinkedReplay (family base) a u (endTrace u) (done u) ∧ Done u (done u) := by
  have d := done_effect u p.live
  exact ⟨c.block path (off := 188) (ops := endCode) (by decide +kernel) (by decide +kernel)
    p.pc ⟨⟨[],rfl,by simp⟩,trivial⟩ d.live,d⟩

attribute [local irreducible] agrees matchesOutput LiftX.lift reference inputBytes

theorem Invocation.success {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u v w z : Cpu} {q : PointMul.Point}
    (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) (x : Stored base s u v false)
    (y : Stored base s v w true) (d : Done w z) : Result base s z := by
  have outside (p : BitVec 64) (h : ¬(outputBuffer s).Contains p) :
      (byteView z.mem).cells p = (byteView u.mem).cells p := by
    rw [d.memory]
    exact (y.outside p (mt (c.written_inside true p) h)).trans
      (x.outside p (mt (c.written_inside false p) h))
  refine ⟨d.stack.trans y.pos.stack,?_,?_,?_,?_,d.live⟩
  · rw [d.pc,y.pos.pc,BitVec.add_assoc]; rfl
  · intro p h k; exact (outside p k).trans (r.frame p h)
  · intro p h
    exact (outside p (fun hit => c.stackOutput p ⟨c.saved_inside p h,hit⟩)).trans (r.saved p h)
  · simp only [agrees,reference_eq,ok,Option.map_some,matchesOutput,d.memory]
    exact ⟨d.status,c.both_coordinates r x y⟩

def serialized (u : Cpu) := done (store true (store false u))
def serializeTrace (u : Cpu) :=
  (storeTrace false u ++ storeTrace true (store false u)) ++ endTrace (store true (store false u))

theorem Invocation.write_output {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {tr} {q : PointMul.Point}
    (path : LinkedReplay (family base) a s tr u) (ok : LiftX.lift (inputBytes s) = some q)
    (r : Converted base s u (coordinates q)) :
    LinkedReplay (family base) a u (serializeTrace u) (serialized u) ∧ Result base s (serialized u) := by
  obtain ⟨a,x⟩ := c.write_path path false ⟨r.pc,r.stack,r.destination,r.live⟩
  obtain ⟨b,y⟩ := c.write_path (path.append a) true x.pos
  obtain ⟨e,d⟩ := c.end_path (path.append (a.append b)) y.pos
  exact ⟨(a.append b).append e,c.success ok r x y d⟩

end Crypto.Secp256k1.Decompress.X86_64
