import Proofs.Secp256k1LiftX.X86Start

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.P256.PointLoad.X86_64 (limbs modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)

def parsed (s : Cpu) := execute checkX (dispatch s)

theorem Invocation.dispatch_engine {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    Engine base s (dispatch s) initialSlots := by
  refine ⟨c.dispatched.regs,?_,?_⟩
  · rw [c.dispatched.memory]; exact c.saved_frame
  · intro slot val h; cases h

theorem Invocation.modulus_at {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (modulusWordsAt (dispatch s)).value = prime := by
  have val := (c.constants c.dispatch_engine).modulus
  unfold modulusWordsAt
  rw [c.dispatched.regs.pool]
  rw [← native_read_view] at val
  exact val

theorem Invocation.coordinate_at {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) :
    (digestWords (byteView (dispatch s).mem) ((dispatch s).regs.get .rbp + 1#64)).value = keyX s := by
  rw [c.dispatched.regs.input,c.dispatched.memory]
  exact congrArg Crypto.P256.ModAdd.Words.value
    (read_be_limbs_on c.input.extent c.saved_input 1 (by decide : 1 + 32 ≤ 33))

structure Parsed (base : BitVec 64) (s t : Cpu) : Prop where
  engine : Engine base s t initialSlots
  status : t.regs.get .rax = 5#64
  value : (limbs t).value = keyX s
  next : t.rip = base + (if keyX s < prime then 120#64 else 563#64)

open Crypto.P256.PointLoad.X86_64 (loadCoordinate comparison_path rangeCheck)
open Crypto.Poly1305.X86_64 (execute_append)

theorem check_tag (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 509#64) = true) :
    (execute checkX s).regs.get .r12 = s.regs.get .r12 := by
  have coordinate := Crypto.P256.PointLoad.X86_64.coordinate_effect s 1 live
  have addr : canonical ((execute (loadCoordinate 1) s).rip + 38#64 + 443#64) = true := by
    rw [coordinate.pc]
    simpa only [BitVec.add_assoc,BitVec.reduceAdd] using target
  have d := comparison_path _ _ (coordinate.live.trans live) addr
  rw [checkX,rangeCheck,execute_append]
  exact (d.other .r12 (by decide)).trans (coordinate.saved .r12 (by decide) (by decide) (by decide) (by decide))

theorem Invocation.parse {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s)
    (site : (dispatch s).rip = base + 54#64) : Parsed base s (parsed s) := by
  have r := c.dispatched.regs
  have e := c.dispatch_engine
  have target : canonical ((dispatch s).rip + 509#64) = true := by
    rw [site,BitVec.add_assoc]
    exact c.canonical_site 563 (by decide +kernel)
  have d := coordinate_effect (dispatch s) r.live target
  have tag := (check_tag (dispatch s) r.live target).trans r.tag
  unfold parsed
  refine ⟨⟨⟨d.stack.trans r.stack,d.input.trans r.input,d.output.trans r.output,d.pool.trans r.pool,tag,d.live⟩,
    by rw [d.memory]; exact e.frame,by rw [d.memory]; exact e.holds⟩,d.status,?_,?_⟩
  · rw [d.words]; exact c.coordinate_at
  · rw [d.next,site,c.modulus_at,show BitVec.ofNat 64 1 = 1#64 from rfl,c.coordinate_at]
    split <;> rw [BitVec.add_assoc,BitVec.add_assoc] <;> rfl

end Crypto.Secp256k1.LiftX.X86_64
