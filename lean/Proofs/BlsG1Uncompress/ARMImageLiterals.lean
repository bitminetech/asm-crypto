import Proofs.BlsG1Uncompress.ARMAmbientEqual

namespace Crypto.BlsG1Uncompress.ARM64
open Arm64 (State)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)

/-- Little-endian literal words required by the linked-image checker. -/
def imageLiteralWords : Literal → Words
  | .one => ⟨0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba, 0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493⟩
  | .four => ⟨0xaa270000000cfff3, 0x53cc0032fc34000a, 0x478fe97a6b0a807f, 0xb1d37ebee6ba24d7, 0x8ec9733bbf78ab2f, 0x09d645513d83de7e⟩
  | .parserRadix => ⟨0xf4df1f341c341746, 0x0a76e6a609d104f1, 0x8de5476c4c95b6d5, 0x67eb88a9939d83c0, 0x9a793e85b519952d, 0x11988fe592cae3aa⟩
  | .rootExponent => ⟨0xee7fbfffffffeaab, 0x07aaffffac54ffff, 0xd9cc34a83dac3d89, 0xd91dd2e13ce144af, 0x92c6e9ed90d2eb35, 0x0680447a8e5ff9a6⟩
  | .rootOne => ⟨0x760900000002fffd, 0xebf4000bc40c0002, 0x5f48985753c758ba, 0x77ce585370525745, 0x5c071a97a256ec6d, 0x15f65ec3fa80e493⟩
  | _ => ⟨0xb9feffffffffaaab, 0x1eabfffeb153ffff, 0x6730d2a0f6b0f624, 0x64774b84f38512bf, 0x4b1ba7b6434bacd7, 0x1a0111ea397fe69a⟩

structure ImageLiterals (base : Address) (m : Arm64.Memory) : Prop where
  words : ∀ kind, readWords m (literalArea base kind).base = imageLiteralWords kind
  inverse : ∀ kind ∈ [Literal.parserModulus, .multiplyModulus, .rootModulus, .signModulus, .signChildModulus],
    m.read64 ((literalArea base kind).base + 48#64) = 0x89f3fffcfffcfffd#64

set_option maxRecDepth 20000 in
theorem constants_of_image_literals {base : Address} {m : Arm64.Memory} (image : ImageLiterals base m) :
    Constants base m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [image.words]; decide +kernel
  · rw [image.words]; decide +kernel
  · rw [image.words]; decide +kernel
  · intro kind member
    rw [image.words]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro kind member
    rw [image.inverse kind member]
    decide +kernel
  · rw [image.words]; decide +kernel
  · rw [image.words]; decide +kernel

structure ImageInvocation (base : Address) where
  cpu : State
  atEntry : cpu.pc = base
  live : cpu.status = .Running
  alignedPC : base.toNat % 4 = 0
  alignedSP : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  alignedInput : (input cpu).base.toNat % 8 = 0
  alignedOutput : (output cpu).base.toNat % 8 = 0
  stackAvailable : 1440 ≤ cpu.sp.toNat
  inputValid : (input cpu).Valid
  outputValid : (output cpu).Valid
  validCode : ∀ i, (codeArea base i).Valid
  validLiteral : ∀ k, (literalArea base k).Valid
  alignedLiteral : ∀ k, (literalArea base k).base.toNat % 8 = 0
  stackOutput : (frame cpu).Disjoint (output cpu)
  separated : ∀ p, (scope base cpu).exclusive p → (scope base cpu).shared p → False
  loaded : ∀ i, (imageAt base i).CodeLoaded cpu.mem
  readInput : ∀ p, (input cpu).Contains p → cpu.mem.canRead p 1 = true
  writeOutput : ∀ p, (output cpu).Contains p → cpu.mem.canWrite p 1 = true
  readFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canRead p 1 = true
  writeFrame : ∀ p, (frame cpu).Contains p → cpu.mem.canWrite p 1 = true
  readLiteral : ∀ k p, (literalArea base k).Contains p → cpu.mem.canRead p 1 = true
  literals : ImageLiterals base cpu.mem



def ImageInvocation.toAmbient {base : Address} (c : ImageInvocation base) : AmbientInvocation base where
  cpu := c.cpu
  atEntry := c.atEntry
  live := c.live
  alignedPC := c.alignedPC
  alignedSP := c.alignedSP
  alignedReturn := c.alignedReturn
  alignedInput := c.alignedInput
  alignedOutput := c.alignedOutput
  stackAvailable := c.stackAvailable
  inputValid := c.inputValid
  outputValid := c.outputValid
  validCode := c.validCode
  validLiteral := c.validLiteral
  alignedLiteral := c.alignedLiteral
  stackOutput := c.stackOutput
  separated := c.separated
  loaded := c.loaded
  readInput := c.readInput
  writeOutput := c.writeOutput
  readFrame := c.readFrame
  writeFrame := c.writeFrame
  readLiteral := c.readLiteral
  constants := constants_of_image_literals c.literals

end Crypto.BlsG1Uncompress.ARM64
