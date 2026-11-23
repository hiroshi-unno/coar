; ModuleID = 'struct_result_inlined_true.c'
source_filename = "struct_result_inlined_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

%struct.triple = type { i32, i32, i32 }

@g = dso_local global i32 0, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @work(ptr noundef %0) #0 !dbg !15 {
  %2 = alloca ptr, align 4
  %3 = alloca %struct.triple, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !20, !DIExpression(), !21)
    #dbg_declare(ptr %3, !22, !DIExpression(), !28)
  call void @make(ptr dead_on_unwind writable sret(%struct.triple) align 4 %3, i32 noundef 1), !dbg !29
  %4 = getelementptr inbounds %struct.triple, ptr %3, i32 0, i32 0, !dbg !30
  %5 = load i32, ptr %4, align 4, !dbg !30
  %6 = getelementptr inbounds %struct.triple, ptr %3, i32 0, i32 1, !dbg !31
  %7 = load i32, ptr %6, align 4, !dbg !31
  %8 = add nsw i32 %5, %7, !dbg !32
  %9 = getelementptr inbounds %struct.triple, ptr %3, i32 0, i32 2, !dbg !33
  %10 = load i32, ptr %9, align 4, !dbg !33
  %11 = add nsw i32 %8, %10, !dbg !34
  store i32 %11, ptr @g, align 4, !dbg !35
  ret ptr null, !dbg !36
}

; Function Attrs: noinline nounwind uwtable
define internal void @make(ptr dead_on_unwind noalias writable sret(%struct.triple) align 4 %0, i32 noundef %1) #0 !dbg !37 {
  %3 = alloca ptr, align 4
  %4 = alloca i32, align 4
  store ptr %0, ptr %3, align 4
  store i32 %1, ptr %4, align 4
    #dbg_declare(ptr %4, !40, !DIExpression(), !41)
    #dbg_declare(ptr %3, !42, !DIExpression(DW_OP_deref), !43)
  %5 = load i32, ptr %4, align 4, !dbg !44
  %6 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 0, !dbg !45
  store i32 %5, ptr %6, align 4, !dbg !46
  %7 = load i32, ptr %4, align 4, !dbg !47
  %8 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 1, !dbg !48
  store i32 %7, ptr %8, align 4, !dbg !49
  %9 = load i32, ptr %4, align 4, !dbg !50
  %10 = getelementptr inbounds %struct.triple, ptr %0, i32 0, i32 2, !dbg !51
  store i32 %9, ptr %10, align 4, !dbg !52
  ret void, !dbg !53
}

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !54 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !57, !DIExpression(), !61)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @work, ptr noundef null) #3, !dbg !62
  %4 = load i32, ptr %2, align 4, !dbg !63
  %5 = call i32 @pthread_join(i32 noundef %4, ptr noundef null), !dbg !64
  %6 = load i32, ptr @g, align 4, !dbg !65
  %7 = icmp ne i32 %6, 3, !dbg !67
  br i1 %7, label %8, label %9, !dbg !68

8:                                                ; preds = %0
  call void @reach_error(), !dbg !69
  br label %9, !dbg !69

9:                                                ; preds = %8, %0
  ret i32 0, !dbg !70
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!6, !7, !8, !9, !10, !11, !12, !13}
!llvm.ident = !{!14}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "g", scope: !2, file: !3, line: 7, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "struct_result_inlined_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "18832126f82d46577d8d914e653116e8")
!4 = !{!0}
!5 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!6 = !{i32 1, !"NumRegisterParameters", i32 0}
!7 = !{i32 7, !"Dwarf Version", i32 5}
!8 = !{i32 2, !"Debug Info Version", i32 3}
!9 = !{i32 1, !"wchar_size", i32 4}
!10 = !{i32 8, !"PIC Level", i32 2}
!11 = !{i32 7, !"PIE Level", i32 2}
!12 = !{i32 7, !"uwtable", i32 2}
!13 = !{i32 7, !"frame-pointer", i32 2}
!14 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!15 = distinct !DISubprogram(name: "work", scope: !3, file: !3, line: 9, type: !16, scopeLine: 9, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !18}
!18 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!19 = !{}
!20 = !DILocalVariable(name: "arg", arg: 1, scope: !15, file: !3, line: 9, type: !18)
!21 = !DILocation(line: 9, column: 18, scope: !15)
!22 = !DILocalVariable(name: "t", scope: !15, file: !3, line: 9, type: !23)
!23 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "triple", file: !3, line: 6, size: 96, elements: !24)
!24 = !{!25, !26, !27}
!25 = !DIDerivedType(tag: DW_TAG_member, name: "a", scope: !23, file: !3, line: 6, baseType: !5, size: 32)
!26 = !DIDerivedType(tag: DW_TAG_member, name: "b", scope: !23, file: !3, line: 6, baseType: !5, size: 32, offset: 32)
!27 = !DIDerivedType(tag: DW_TAG_member, name: "c", scope: !23, file: !3, line: 6, baseType: !5, size: 32, offset: 64)
!28 = !DILocation(line: 9, column: 39, scope: !15)
!29 = !DILocation(line: 9, column: 43, scope: !15)
!30 = !DILocation(line: 9, column: 58, scope: !15)
!31 = !DILocation(line: 9, column: 64, scope: !15)
!32 = !DILocation(line: 9, column: 60, scope: !15)
!33 = !DILocation(line: 9, column: 70, scope: !15)
!34 = !DILocation(line: 9, column: 66, scope: !15)
!35 = !DILocation(line: 9, column: 54, scope: !15)
!36 = !DILocation(line: 9, column: 73, scope: !15)
!37 = distinct !DISubprogram(name: "make", scope: !3, file: !3, line: 8, type: !38, scopeLine: 8, flags: DIFlagPrototyped, spFlags: DISPFlagLocalToUnit | DISPFlagDefinition, unit: !2, retainedNodes: !19)
!38 = !DISubroutineType(types: !39)
!39 = !{!23, !5}
!40 = !DILocalVariable(name: "v", arg: 1, scope: !37, file: !3, line: 8, type: !5)
!41 = !DILocation(line: 8, column: 31, scope: !37)
!42 = !DILocalVariable(name: "t", scope: !37, file: !3, line: 8, type: !23)
!43 = !DILocation(line: 8, column: 50, scope: !37)
!44 = !DILocation(line: 8, column: 59, scope: !37)
!45 = !DILocation(line: 8, column: 55, scope: !37)
!46 = !DILocation(line: 8, column: 57, scope: !37)
!47 = !DILocation(line: 8, column: 68, scope: !37)
!48 = !DILocation(line: 8, column: 64, scope: !37)
!49 = !DILocation(line: 8, column: 66, scope: !37)
!50 = !DILocation(line: 8, column: 77, scope: !37)
!51 = !DILocation(line: 8, column: 73, scope: !37)
!52 = !DILocation(line: 8, column: 75, scope: !37)
!53 = !DILocation(line: 8, column: 80, scope: !37)
!54 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 10, type: !55, scopeLine: 10, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !19)
!55 = !DISubroutineType(types: !56)
!56 = !{!5}
!57 = !DILocalVariable(name: "th", scope: !54, file: !3, line: 11, type: !58)
!58 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !59, line: 27, baseType: !60)
!59 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!60 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!61 = !DILocation(line: 11, column: 13, scope: !54)
!62 = !DILocation(line: 12, column: 3, scope: !54)
!63 = !DILocation(line: 13, column: 16, scope: !54)
!64 = !DILocation(line: 13, column: 3, scope: !54)
!65 = !DILocation(line: 14, column: 7, scope: !66)
!66 = distinct !DILexicalBlock(scope: !54, file: !3, line: 14, column: 7)
!67 = !DILocation(line: 14, column: 9, scope: !66)
!68 = !DILocation(line: 14, column: 7, scope: !54)
!69 = !DILocation(line: 14, column: 15, scope: !66)
!70 = !DILocation(line: 15, column: 3, scope: !54)
